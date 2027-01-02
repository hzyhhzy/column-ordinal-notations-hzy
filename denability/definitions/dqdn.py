"""DQDN. A data column points left. A run column activates a term.
The four atoms with numerical arguments are g, tx, v and n."""


def limit(n):
    return tuple(c for k in range(n) for c in (("g", k), ("run", 2 * k)))


def kind(a):
    if not a:
        return "zero"
    return "limit" if a[-1][0] == "run" else "successor"


def pred(a):
    return a[:-1]


def expand(a, n):
    if not n or kind(a) != "limit":
        return a[:-1]
    out = list(a[:-1])
    nodes, positions = {}, {}
    for i, c in enumerate(out):
        tag, *args = c
        if tag != "run":
            x = c if tag in ATOMS else (tag, *(nodes[j] for j in args))
            nodes[i] = x
            positions.setdefault(x, i)

    # Write each missing subterm once, children before their parent.
    def emit(x):
        if x not in positions:
            c = x if x[0] in ATOMS else (x[0], *(emit(y) for y in x[1:]))
            positions[x] = len(out)
            out.append(c)
        return positions[x]

    root = nodes[a[-1][1]]
    leaf = ("v", 0)
    for i in range(n):
        positions.setdefault(leaf, len(out))
        out.append(leaf)
        choice = fair_choice(i)
        x = (
            builder_child(root, choice)
            if root[0] in ("b", "g")
            else reduce_once(root, choice)
        )
        out.append(("run", emit(x)) if active(x) else leaf)
    return tuple(out)


ATOMS = {"v", "n", "g", "tx", "ks", "ke", "nil", "tn"}


def active(x):
    tag, *args = x
    if tag == "a":
        return args[0][0] == "l" or active(args[0])
    if tag in ("s", "q", "r"):
        return args[-1][0] == "n" or active(args[-1])
    return tag in ("g", "b")


def reduce_once(x, choice):
    tag, *args = x
    i = 2 if tag == "r" else 0
    y = args[i]
    if tag == "a" and y[0] == "l":
        return walk(y[1], args[1], True)
    if tag != "a" and y[0] == "n":
        if tag == "q":
            return ("n", choice)
        if tag == "s":
            return ("n", y[1] + 1)
        z, f, _ = args
        if not y[1]:
            return z
        p = ("n", y[1] - 1)
        return ("a", ("a", f, p), ("r", z, f, p))
    args[i] = reduce_once(y, choice)
    return (tag, *args)


# De Bruijn shift by p, or substitution of p for the variable at depth d.
def walk(x, p, substitute=False, d=0):
    tag, *args = x
    if tag in ("v", "tx"):
        k = args[0]
        if k < d:
            return x
        if substitute:
            return walk(p, d) if k == d else (tag, k - 1)
        need(k + p >= d)
        return (tag, k + p)
    if tag in ATOMS:
        return x
    if tag in ("tf", "tl"):
        return (tag, args[0], walk(args[1], p, substitute, d + 1))
    return (tag, *(walk(y, p, substitute, d + (tag == "l")) for y in args))


def kind_height(x):
    return 0 if x[0] == "ks" else 1 + max(map(kind_height, x[1:]))


def available(library, sort):
    stack, seen, result = [library], set(), []
    while stack:
        x = stack.pop()
        if x in seen:
            continue
        seen.add(x)
        if x[0] in SORT_TAGS[sort]:
            result.append(x)
        if x[0] not in ATOMS:
            stack.extend(reversed(x[1:]))
    return result


class BadConstruction(ValueError):
    pass


def need(condition, message="inapplicable construction"):
    if not condition:
        raise BadConstruction(message)


def fair_choice(index):
    """Every m first occurs by 2m+1 and occurs infinitely often."""
    shifted = index + 2
    trailing = (shifted & -shifted).bit_length() - 1
    odd_part = shifted >> trailing
    return max(0, (odd_part - 3) // 2)


# Each argument is one independent field, not a packed program number.
RULES = (
    ("kind_arrow", ("kind", "kind")),
    ("kind_context", ("kctx", "kind")),
    ("term_context", ("kctx",)),
    ("extend_context", ("ctx", "type")),
    ("lift_context", ("ctx", "kind")),
    ("nat_type", ("kctx",)),
    ("type_variable", ("kctx", "number")),
    ("type_arrow", ("type", "type")),
    ("type_forall", ("type",)),
    ("type_lambda", ("type",)),
    ("type_application", ("type", "type")),
    ("weaken_type", ("type", "kind")),
    ("variable", ("ctx", "number")),
    ("number", ("ctx", "number")),
    ("lambda", ("term",)),
    ("application", ("term", "term")),
    ("polymorphic", ("term",)),
    ("instantiate", ("term", "type")),
    ("successor", ("term",)),
    ("query", ("term",)),
    ("recursor", ("term", "term", "term")),
    ("type_of", ("term",)),
    ("equality_refl", ("type",)),
    ("equality_sym", ("equal",)),
    ("equality_trans", ("equal", "equal")),
    ("type_beta", ("type", "number")),
    ("type_eta", ("type", "number")),
    ("convert", ("term", "equal")),
)

SORT_TAGS = {
    "kind": {"ks", "kk"},
    "kctx": {"ke", "kc"},
    "ctx": {"ct"},
    "type": {"tp"},
    "term": {"ep"},
    "equal": {"eq"},
}


def parts(node, tag=None):
    actual, *args = node
    need(tag is None or tag == actual, "wrong object sort")
    return args


def linked(node, tag, end="nil"):
    result = []
    while node[0] != end:
        value, node = parts(node, tag)
        result.append(value)
    return result


def list_of(values, tag):
    result = ("nil",)
    for value in reversed(values):
        result = (tag, value, result)
    return result


def builder(level, fuel, library, pending=None):
    pending = ("nil",) if pending is None else pending
    return ("b", ("n", level), ("n", fuel), ("bf", library, pending))


def builder_child(root, choice):
    if root[0] == "g":
        return builder(root[1], choice, initial_library())
    level_node, fuel_node, frame = parts(root, "b")
    level, fuel = (parts(level_node, "n")[0], parts(fuel_node, "n")[0])
    library, pending = parts(frame, "bf")
    entries = linked(library, "li")
    if fuel == 0:
        for entry in entries:
            if entry[0] != "ep":
                continue
            context, typ, value = parts(entry, "ep")
            delta, declarations = parts(context, "ct")
            if delta[0] == "ke" and declarations[0] == "nil" and (typ[0] == "tn"):
                return value
        return ("n", 0)
    if pending[0] == "nil":
        pending = ("bp", ("n", choice % len(RULES)), ("nil",))
    else:
        rule_node, arguments = parts(pending, "bp")
        rule, sorts = RULES[parts(rule_node, "n")[0]]
        chosen = list(reversed(linked(arguments, "al")))
        if len(chosen) < len(sorts):
            sort = sorts[len(chosen)]
            if sort == "number":
                argument = ("n", choice)
            else:
                candidates = available(library, sort)
                if not candidates:
                    return ("n", 0)
                argument = candidates[choice % len(candidates)]
            pending = ("bp", rule_node, ("al", argument, arguments))
        else:
            try:
                entry = construct(rule, chosen, level)
            except BadConstruction:
                return ("n", 0)
            library = ("li", entry, library)
            pending = ("nil",)
    return builder(level, fuel - 1, library, pending)


def type_step(root, address, eta=False):
    """Address 0 is the root. A binder has only a body at child zero."""
    directions = []
    address += 1
    while address > 1:
        directions.append(address & 1)
        address //= 2
    node, path = (root, [])
    for side in reversed(directions):
        tag, *args = node
        if tag in ("tf", "tl"):
            need(side == 0)
            slot = 1
        else:
            need(tag in ("ta", "tt"))
            slot = side
        path.append((node, slot))
        node = args[slot]
    tag, *args = node
    if eta:
        need(tag == "tl")
        function, variable = parts(args[1], "tt")
        need(variable == ("tx", 0))
        result = walk(function, -1)
    else:
        need(tag == "tt")
        _, body = parts(args[0], "tl")
        result = walk(body, args[1], True)
    for parent, slot in reversed(path):
        tag, *args = parent
        args[slot] = result
        result = (tag, *args)
    return result


def construct(rule, args, level):
    """One local rule. All premises came from this level's valid library."""
    nil, star, nat = (("nil",), ("ks",), ("tn",))

    def tp(delta, kind, value):
        return ("tp", delta, kind, value)

    def ep(context, typ, value):
        return ("ep", context, typ, value)

    def same_context(proofs):
        decoded = [parts(x, "ep") for x in proofs]
        need(all((x[0] == decoded[0][0] for x in decoded)))
        return decoded

    if rule == "kind_arrow":
        result = ("kk", *args)
        need(level > 0 and kind_height(result) < level)
        return result
    if rule == "kind_context":
        need(level > 0)
        return ("kc", args[1], args[0])
    if rule == "term_context":
        return ("ct", args[0], nil)
    if rule in ("extend_context", "lift_context"):
        delta, declarations = parts(args[0], "ct")
        if rule == "extend_context":
            delta2, kind, typ = parts(args[1], "tp")
            need(delta == delta2 and kind == star)
            declarations = ("dl", typ, declarations)
        else:
            need(level > 0)
            delta = ("kc", args[1], delta)
            declarations = list_of([walk(a, 1) for a in linked(declarations, "dl")], "dl")
        return ("ct", delta, declarations)
    if rule == "nat_type":
        return tp(args[0], star, nat)
    if rule == "type_variable":
        kinds = linked(args[0], "kc", "ke")
        index = parts(args[1], "n")[0]
        need(index < len(kinds))
        return tp(args[0], kinds[index], ("tx", index))
    if rule in ("type_arrow", "type_application"):
        d1, k1, a1 = parts(args[0], "tp")
        d2, k2, a2 = parts(args[1], "tp")
        need(d1 == d2)
        if rule == "type_arrow":
            need(k1 == k2 == star)
            return tp(d1, star, ("ta", a1, a2))
        domain, codomain = parts(k1, "kk")
        need(domain == k2)
        return tp(d1, codomain, ("tt", a1, a2))
    if rule in ("type_forall", "type_lambda"):
        delta, kind, typ = parts(args[0], "tp")
        parameter_kind, parent = parts(delta, "kc")
        if rule == "type_forall":
            need(kind == star)
            return tp(parent, star, ("tf", parameter_kind, typ))
        result_kind = ("kk", parameter_kind, kind)
        need(level > 0 and kind_height(result_kind) < level)
        return tp(parent, result_kind, ("tl", parameter_kind, typ))
    if rule == "weaken_type":
        need(level > 0)
        delta, kind, typ = parts(args[0], "tp")
        return tp(("kc", args[1], delta), kind, walk(typ, 1))
    if rule in ("variable", "number"):
        delta, declarations = parts(args[0], "ct")
        value = parts(args[1], "n")[0]
        if rule == "number":
            return ep(args[0], nat, args[1])
        types = linked(declarations, "dl")
        need(value < len(types))
        return ep(args[0], types[value], ("v", value))
    if rule == "lambda":
        context, typ, value = parts(args[0], "ep")
        delta, declarations = parts(context, "ct")
        domain, parent = parts(declarations, "dl")
        return ep(("ct", delta, parent), ("ta", domain, typ), ("l", value))
    if rule == "application":
        f, x = same_context(args)
        domain, codomain = parts(f[1], "ta")
        need(domain == x[1])
        return ep(f[0], codomain, ("a", f[2], x[2]))
    if rule == "polymorphic":
        context, typ, value = parts(args[0], "ep")
        delta, declarations = parts(context, "ct")
        kind, parent = parts(delta, "kc")
        old = list_of([walk(a, -1) for a in linked(declarations, "dl")], "dl")
        return ep(("ct", parent, old), ("tf", kind, typ), value)
    if rule == "instantiate":
        context, typ, value = parts(args[0], "ep")
        kind, body = parts(typ, "tf")
        delta, actual_kind, argument = parts(args[1], "tp")
        need(delta == parts(context, "ct")[0] and kind == actual_kind)
        return ep(context, walk(body, argument, True), value)
    if rule in ("successor", "query"):
        context, typ, value = parts(args[0], "ep")
        need(typ == nat)
        return ep(context, nat, ("s" if rule == "successor" else "q", value))
    if rule == "recursor":
        z, s, n = same_context(args)
        need(n[1] == nat and s[1] == ("ta", nat, ("ta", z[1], z[1])))
        return ep(z[0], z[1], ("r", z[2], s[2], n[2]))
    if rule == "type_of":
        context, typ, _ = parts(args[0], "ep")
        return tp(parts(context, "ct")[0], star, typ)
    if rule == "equality_refl":
        return ("eq", args[0], args[0])
    if rule == "equality_sym":
        left, right = parts(args[0], "eq")
        return ("eq", right, left)
    if rule == "equality_trans":
        left, middle1 = parts(args[0], "eq")
        middle2, right = parts(args[1], "eq")
        need(middle1 == middle2)
        return ("eq", left, right)
    if rule in ("type_beta", "type_eta"):
        delta, kind, typ = parts(args[0], "tp")
        address = parts(args[1], "n")[0]
        result = type_step(typ, address, rule == "type_eta")
        return ("eq", args[0], tp(delta, kind, result))
    if rule == "convert":
        context, typ, value = parts(args[0], "ep")
        left, right = parts(args[1], "eq")
        delta, kind, source = parts(left, "tp")
        delta2, kind2, target = parts(right, "tp")
        need(
            delta == delta2 == parts(context, "ct")[0]
            and kind == kind2 == star
            and (typ == source)
        )
        return ep(context, target, value)
    raise BadConstruction("unknown rule")


def initial_library():
    nil, delta, star, nat = ((t,) for t in ("nil", "ke", "ks", "tn"))
    context = ("ct", delta, nil)
    entries = [
        star,
        delta,
        context,
        ("tp", delta, star, nat),
        ("ep", context, nat, ("n", 0)),
    ]
    result = nil
    for entry in entries:
        result = ("li", entry, result)
    return result
