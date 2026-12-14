"""One unbatched L_P path and its ordinary parent sets up to the first reset.

This is a small checker for the exhibited path, not a parser or a proof
checker for general programs. All formal names used below are distinct.
Private names carried by a closure are those in its birth context.
"""
from dataclasses import dataclass

M, HEIGHT, BUDGET = 7, 8, 12


def atom(family, arg):
    return ("member", family, arg)


def command(*args, bind=None):
    assert len(args) <= 2
    return ("command", bind, args)


def K(arg):
    return command(arg)


def rank(ty):
    return 0 if isinstance(ty, str) or ty[0] == "member" else 1+max((rank(t) for t in ty[2]), default=0)


def low(ty):
    if isinstance(ty, str) or ty[0] == "member":
        return True
    return ty[1] not in {"G", "F"} and all(map(low, ty[2]))


def replace(ty, formal, actual):
    if isinstance(ty, str):
        return actual if ty == formal else ty
    if ty[0] == "member":
        return atom(replace(ty[1], formal, actual), replace(ty[2], formal, actual))
    if ty[1] == formal:
        return ty
    assert ty[1] != actual
    return command(*(replace(t, formal, actual) for t in ty[2]), bind=ty[1])


def A(family, y):
    return command(atom(family, y), K(y))


def D(y):
    return command(K(A("G", y)), bind="G")


def names(ty):
    if isinstance(ty, str):
        return {ty}
    if ty[0] == "member":
        return {ty[1], ty[2]}
    return set().union(*(names(t) for t in ty[2])) - {ty[1]}


@dataclass
class Closure:
    ty: tuple
    env: object
    grade: int
    label: str


class Frame:
    def __init__(self):
        self.vars = {"e"}
        self.defs = {}
        self.values = {}
        self.fuel = BUDGET
        self.coords = {}

    def copy(self):
        x = Frame()
        x.vars = self.vars.copy()
        x.defs = self.defs.copy()
        x.values = self.values.copy()
        x.fuel = self.fuel
        x.coords = self.coords.copy()
        return x


# Independent ordinary parent calculation. We do not use MCS finite widths.
class Placement:
    def __init__(self):
        self.t = BUDGET
        self.anc = {self.t: [set(range(BUDGET)) for _ in range(HEIGHT+1)]}
        self.birth = {}

    def add(self, tag):
        t, anc = self.t, self.anc[self.t]
        p = max(anc[HEIGHT])
        self.birth[tag] = t
        self.t = 2*t-p
        assert self.t < 5000
        # Two seams. They have the same shorter fuel chain. In a lower
        # row the second seam reaches the first and the intervening copy.
        self.anc[self.t] = [s | {v+t-p for v in s if v >= p} for s in anc[:HEIGHT]]
        self.anc[self.t].append(anc[HEIGHT] - {p})
        self.anc[t] = anc[:HEIGHT] + [anc[HEIGHT] - {p}]
        return t

    def enter(self, position, row, grade):
        old = self.anc[self.t]
        assert position in old[row]
        assert grade <= len(self.anc[position][HEIGHT])
        self.anc[self.t] = old[:row] + self.anc[position][row:]

    def check_open(self):
        b, table, t = self.birth, self.anc, self.t
        assert b["X"] in table[b["f"]][7]
        assert b["f"] in table[b["ticket"]][4]
        assert b["F"] in table[b["ticket"]][6] & table[t][6]
        assert b["kf"] in table[t][5]
        common = table[t][6] & table[b["ticket"]][5]
        assert b["f"] not in table[t][4]
        assert max(common) < b["X"]
        print("single allocations", b)
        print("first failed test at", t, "latest common ancestor", max(common),
              "argument", b["X"], "direct payload unavailable")


frame, graph, moves = Frame(), Placement(), []


def pay(label):
    assert frame.fuel > 0
    frame.fuel -= 1
    if graph is not None:
        p = graph.add(label)
        frame.coords[label] = p
    moves.append(label)


def new(name, ty, param=None):
    assert name not in frame.vars
    assert names(ty) <= frame.vars | {param}
    assert rank(ty)+2 <= M
    if not low(ty):
        assert ty[1] == "G" and len(ty[2]) == 1
        cb, = ty[2]
        assert cb[1] is None and len(cb[2]) == 1 and low(cb[2][0])
    pay(name)
    frame.vars.add(name)
    frame.defs[name] = (param, ty)


def alloc(label, ty, fuel):
    assert ty[0] == "command" and names(ty) <= frame.vars and rank(ty) <= M
    assert 0 <= fuel < frame.fuel
    # Only one closure per instruction, including commands binding families.
    obj = Closure(ty, frame.copy(), fuel, label)
    pay(label)
    frame.values[label] = (ty, obj)


def seen(head, arg):
    param, body = frame.defs[head]
    if arg is None:
        assert param is None
        return head, body
    assert arg in frame.vars and param is not None
    return atom(head, arg), replace(body, param, arg)


def pack(label, head, arg, ref):
    ty, body = seen(head, arg)
    inc, raw = frame.values[ref]
    assert inc == body
    pay(label)
    frame.values[label] = ty, raw


def call(label, actual, args, opened=None):
    global frame
    public, saved = frame.values[label]
    assert isinstance(saved, Closure)
    _, formal, inputs = public
    _, private, local = saved.ty
    assert (formal is None) == (private is None) == (actual is None)
    assert len(args) == len(inputs) == len(local)
    if actual is not None:
        assert actual in frame.vars
        assert (formal == "G") == (actual == "F")
        inputs = tuple(replace(t, formal, actual) for t in inputs)
    dest = saved.env.copy()
    dest.fuel = saved.grade
    if private is not None:
        assert private not in dest.vars
        dest.vars.add(private)
    for (src, dst), required, restored in zip(args, inputs, local):
        ty, obj = frame.values[src]
        if opened is not None:
            stamp, ty0 = seen(*opened)
            assert ty == stamp
            ty = ty0
        assert required == ty, (label, required, ty)
        assert names(restored) <= dest.vars
        dest.values[dst] = restored, obj
        if graph is not None:
            assert frame.coords[src] in graph.anc[graph.t][rank(required)]
            dest.coords[dst] = frame.coords[src]
    if graph is not None:
        assert opened is None
        graph.enter(frame.coords[label], rank(public), saved.grade)
    moves.append("call-" + saved.label)
    frame = dest


def main():
    global graph
    new("F", D("Y"), "Y")
    alloc("reader", command(atom("F", "Y"), K("Y"), bind="Y"), 2)
    new("Z", "e")
    payload = K(K(K(K(K("Z")))))
    new("X", payload)
    alloc("k", K(payload), 0)
    alloc("kx", K("X"), 0)
    alloc("f", D("X"), 3)
    pack("ticket", "F", "X", "f")
    call("reader", "X", [("ticket", "in"), ("kx", "cont")])
    assert "X" not in frame.vars and "Y" not in frame.defs
    alloc("ka", K(A("F", "Y")), 0)
    alloc("kf", K(D("Y")), 0)
    graph.check_open()
    graph = None  # Continue with logical game rules only, no rank claim.
    call("kf", None, [("in", "run")], ("F", "Y"))
    call("run", "F", [("ka", "take")])
    assert "G" not in frame.defs and "X" in frame.defs
    alloc("g", A("G", "X"), 2)
    call("take", None, [("g", "work")])
    call("work", None, [("in", "unused"), ("cont", "cb")])
    alloc("v", payload, 0)
    pack("out", "X", None, "v")
    call("cb", None, [("out", "result")])
    call("k", None, [("result", "read")], ("X", None))
    assert frame.values["read"][1].label == "v"
    print(len(moves), "logical moves. Closure receiving the new value is k.")


if __name__ == "__main__":
    main()
