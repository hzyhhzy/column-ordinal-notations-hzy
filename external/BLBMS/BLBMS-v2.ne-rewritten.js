/*
 * BLBMS version 2（星号规则）— Notation Explorer rewritten 自定义脚本。
 * 候选序数记号的可执行定义；有限测试不构成良序证明。
 * 主显示为 BBM 矩阵（标记列标），支持直接输入与跳转。
 * 等价显示：标记层级，以及带列末的 iblp 行。
 * 层级：G 为父列列末时为 1，否则为 G 所指项的层级加 1。
 * 标记层级目前仅供显示；输入仍使用 BBM 矩阵形式。
 * 零：0 或空串；极限：Limit；例如 ()(1^(2,1))。
 * 星号写在数值之后：2*^(3,3)。
 *
 * 比较、极限表达式及特殊展开的原生复制形状沿用此前脚本。
 * 一般展开：先按 BBMS 复制，按四条规则迁移 true g，再真实补全。
 * 特殊展开：设被删空列的直接外部项为 e。先记录旧 G，再复制：
 *   true g 在 e 之前：指向保留前缀中的原对应对象；
 *   true g 是 e 或位于其后：指向同一份副本中的对应对象。
 *   原生复制结束后执行真实补全，最终重新核验 G=true g。
 *
 * both：
 *   从当前目标项沿 G 链到根列 R，沿途项全部带星号；
 *   不检查 R 中终点的星号。
 * targetOnly：
 *   沿途遇到无星项，或 G 链没有到达 R 中的项。
 *
 * 求当前末请求项的 G 时，下一步就是候选根项，
 * 因此只检查该请求项的星号。
 *
 * 选取 G 不再比较附高。
 * 补全时只在末请求尚未到达 true g 时执行 rootOnly。
 * 不会在解析或显示时悄悄补全输入。
 * 矩阵大小比较沿用 BBM 骨架，忽略星号。
 * 缺失的 G 取父列列末；列末只是边界，不是可补入的项。
 *
 * true g 用对象身份跟踪，编号变化不会改变引用。
 * 补入项的父列取本次扫描的 R，true g 取当前 R 首项。
 * 其附高内的 true g 通过此前 both 配对和本次复制对应关系迁移。
 *
 * Limit[n] 全部无星；
 * 复制保留星号；
 * 补入的项本身带星，附高保留源星号。
 *
 * 每次展开先复制输入，
 * 沿最右展开分支去掉末项及全部外部项的星号，再计算旧 G。
 * 特殊展开的末列为空时，从该空列的直接外部项向外去星，
 * 不改动保留附高内的星号。
 *
 * 每次补入后从头检查，
 * 最后独立重算全部 G，要求 G=true g。
 *
 * v2 特殊展开的证明框架约定（不是程序已证明的定理）：
 * 阶段 1 新增标签位于旧 e 的前一个标签与旧 e 标签之间；
 * 阶段 1 结束后丢弃严格高于旧 e 标签的标签；
 * 阶段 2 允许向上反射，
 * 沿用只为真实补全新增项分配这些标签的限制。
 *
 * Node.js:
 * const N = require('./blbms-v2.js');
 * const x = N.parse('()(1^(2,1))');
 * console.log(N.nativeDisplay(N.FS(x, 1)));
 * console.log(N.traceFS(x, 1));
 */

(function () {
    'use strict';

    const CONFIG = {
        maxNodes: 20000,
        maxWork: 2000000,
        maxDepth: 128,
        maxIndex: 1000,
    };

    const LIMIT = Infinity;

    const last = a => a[a.length - 1];

    const sign = (a, b) =>
        a === b ? 0 : a < b ? -1 : 1;

    const fail = message => {
        throw new Error('BLBMS v2：' + message);
    };

    function natural(x, name) {
        if (!Number.isSafeInteger(x) || x < 0) {
            fail(name + ' 必须是非负安全整数。');
        }
    }

    function budget() {
        let work = 0;

        return () => {
            if (++work > CONFIG.maxWork) {
                fail('超过计算上限；未返回截断近似值。');
            }
        };
    }

    function lex(a, b, cmp) {
        for (let k = 0; k < Math.min(a.length, b.length); k++) {
            const c = cmp(a[k], b[k]);
            if (c) return c;
        }

        return sign(a.length, b.length);
    }

    function compare(a, b) {
        if (a === LIMIT || b === LIMIT) {
            return sign(a === LIMIT, b === LIMIT);
        }

        return lex(
            a,
            b,
            (x, y) => lex(
                x,
                y,
                (u, v) =>
                    sign(u.value, v.value) ||
                    compare(u.height, v.height)
            )
        );
    }

    function validate(expr) {
        if (expr === LIMIT) return;

        let nodes = 0;

        function walk(x, base, depth) {
            if (!Array.isArray(x) || depth > CONFIG.maxDepth) {
                fail('矩阵结构或嵌套深度不合法。');
            }

            for (let c = 0; c < x.length; c++) {
                if (!Array.isArray(x[c])) {
                    fail('列必须是数组。');
                }

                if (++nodes > CONFIG.maxNodes) {
                    fail('超过节点数量上限。');
                }

                for (const e of x[c]) {
                    if (
                        !e ||
                        !Number.isSafeInteger(e.value) ||
                        e.value < 0 ||
                        e.value >= base + c
                    ) {
                        fail('项的父列必须是其作用域中更早的可见列。');
                    }

                    if (
                        e.starred !== undefined &&
                        typeof e.starred !== 'boolean'
                    ) {
                        fail('starred 必须是布尔值。');
                    }

                    if (++nodes > CONFIG.maxNodes) {
                        fail('超过节点数量上限。');
                    }

                    walk(e.height, base + c + 1, depth + 1);
                }
            }
        }

        walk(expr, 0, 0);
    }

    // 同时用于原生复制、owner 平移以及替换最右分支中的尾列。
    function transport(
        x,
        threshold,
        delta,
        depth,
        replacement,
        tick
    ) {
        const out = [];

        for (let c = 0; c < x.length; c++) {
            tick();

            if (depth === 0 && c === x.length - 1) {
                for (const col of replacement) {
                    out.push(col);
                }

                continue;
            }

            out.push(x[c].map((e, k) => {
                tick();

                const next =
                    depth > 0 &&
                    c === x.length - 1 &&
                    k === x[c].length - 1
                        ? depth - 1
                        : -1;

                const value =
                    e.value >= threshold
                        ? e.value + delta
                        : e.value;

                if (!Number.isSafeInteger(value)) {
                    fail('父列编号超过安全整数范围。');
                }

                return {
                    value,
                    starred: !!e.starred,
                    height: transport(
                        e.height,
                        threshold,
                        delta,
                        next,
                        replacement,
                        tick
                    ),
                };
            }));
        }

        return out;
    }

    function clone(x, tick = budget()) {
        return x === LIMIT
            ? LIMIT
            : transport(x, Infinity, 0, -1, [], tick);
    }

    function parse(text) {
        const s = String(text).trim();

        if (/^(Limit|Infinity|∞)$/i.test(s)) {
            return LIMIT;
        }

        if (s === '' || s === '0' || s === '[]') {
            return [];
        }

        if (s.length > 1000000) {
            fail('输入过长。');
        }

        let p = 0;
        let nodes = 0;

        const ws = () => {
            while (/\s/.test(s[p] || '') && p < s.length) {
                p++;
            }
        };

        function num() {
            ws();

            const start = p;

            while (p < s.length && /[0-9]/.test(s[p])) {
                p++;
            }

            if (p === start) {
                fail('位置 ' + (p + 1) + ' 应为整数。');
            }

            const n = Number(s.slice(start, p));
            natural(n, '输入编号');

            return n;
        }

        function expr(depth) {
            if (depth > CONFIG.maxDepth) {
                fail('输入嵌套过深。');
            }

            const result = [];

            ws();

            while (s[p] === '(') {
                p++;
                ws();

                const col = [];

                if (++nodes > CONFIG.maxNodes) {
                    fail('输入节点过多。');
                }

                while (s[p] !== ')' && s[p] !== ':') {
                    const value = num() - 1;

                    ws();

                    const starred = s[p] === '*';

                    if (starred) {
                        p++;
                        ws();
                    }

                    let height = [];

                    if (s[p] === '^') {
                        p++;
                        height = expr(depth + 1);

                        if (!height.length) {
                            fail('^ 后缺少附高。');
                        }
                    }

                    if (++nodes > CONFIG.maxNodes) {
                        fail('输入节点过多。');
                    }

                    col.push({
                        value,
                        starred,
                        height,
                    });

                    ws();

                    if (s[p] !== ',') break;

                    p++;
                    ws();
                }

                if (s[p] === ':') {
                    p++;
                    num();
                    ws();
                }

                if (s[p++] !== ')') {
                    fail('缺少右括号。');
                }

                while (
                    col.length &&
                    last(col).value === -1 &&
                    !last(col).height.length &&
                    !last(col).starred
                ) {
                    col.pop();
                }

                result.push(col);
                ws();
            }

            return result;
        }

        const result = expr(0);

        if (p !== s.length) {
            fail('位置 ' + (p + 1) + ' 有无法识别的内容。');
        }

        inspect(result);

        return result;
    }

    function itemLabel(e, mode) {
        const v = String(e.value + 1);

        if (!e.starred) return v;

        return mode === 'latex'
            ? '\\overset{\\ast}{' + v + '}'
            : v + '*';
    }

    function nativeDisplay(x, mode = 'plain') {
        if (x === LIMIT) {
            return mode === 'latex'
                ? '\\mathrm{Limit}'
                : 'Limit';
        }

        return x.map(col =>
            '(' +
            col.map(e => {
                const v = itemLabel(e, mode);

                if (!e.height.length) return v;

                const h = nativeDisplay(e.height, mode);

                if (mode === 'html') {
                    return v + '<sup>' + h + '</sup>';
                }

                if (mode === 'latex') {
                    return v + '^{' + h + '}';
                }

                return v + '^' + h;
            }).join(',') +
            ')'
        ).join('');
    }

    function isLimit(x) {
        return (
            x === LIMIT ||
            (x.length > 0 && last(x).length > 0)
        );
    }

    function infinityFS(n) {
        if (!n) return [[]];

        let col = [{
            value: n - 1,
            starred: false,
            height: [],
        }];

        for (let k = n - 2; k >= 0; k--) {
            col = [{
                value: k,
                starred: false,
                height: [col],
            }];
        }

        return [[], col];
    }

    // G 引用项对象；引用列数组时，表示该列的列末。
    function indexTree(expr, tick) {
        const nodes = [];
        const entries = [];
        const columns = [];
        const info = new Map();

        function add(u) {
            tick();

            u.i = nodes.length;
            nodes.push(u);

            if (nodes.length > CONFIG.maxNodes) {
                fail('超过含列末的节点数量上限。');
            }

            return u;
        }

        function walk(x, visible, owner, depth) {
            if (depth > CONFIG.maxDepth) {
                fail('嵌套深度超过上限。');
            }

            const scope = visible.slice();

            for (const col of x) {
                const c = add({
                    kind: 'column',
                    node: col,
                    address: scope.length,
                    owner,
                });

                columns.push(c);
                info.set(col, c);
                scope.push(col);

                for (const e of col) {
                    const parent = scope[e.value];

                    if (!parent || e.value >= c.address) {
                        fail('父列不在更早的可见作用域中。');
                    }

                    const u = add({
                        kind: 'entry',
                        node: e,
                        col,
                        owner: c,
                        parent,
                    });

                    entries.push(u);
                    info.set(e, u);

                    walk(e.height, scope, e, depth + 1);

                    u.end = nodes.length;
                }

                c.endNode = add({
                    kind: 'columnEnd',
                    node: col,
                    owner: c,
                });
            }
        }

        walk(expr, [], null, 0);

        return {
            nodes,
            entries,
            columns,
            info,
        };
    }

    function position(ref, index) {
        const u = index.info.get(ref);

        if (!u) {
            fail('true g 指向已经不存在的对象。');
        }

        return Array.isArray(ref)
            ? u.endNode.i
            : u.i;
    }

    /*
     * 已处理项的 G 从 known 读取。
     * 当前请求的下一步由本次扫描选取，避免循环定义。
     *
     * 检查起点和中间项的星号；
     * 到达 rootColumn 中的项后立即返回，不检查终点星号。
     */
    function allStarredToRoot(
        target,
        rootColumn,
        request,
        index,
        known,
        tick
    ) {
        let current = target;
        const seen = new Set();

        while (!Array.isArray(current)) {
            tick();

            const u = index.info.get(current);

            if (!u) {
                fail('G 链引用了不存在的项。');
            }

            if (u.col === rootColumn) {
                return true;
            }

            if (!current.starred) {
                return false;
            }

            if (current === request.node) {
                // 当前请求的父列正是 rootColumn。
                return true;
            }

            if (seen.has(current)) {
                fail('G 链出现循环。');
            }

            seen.add(current);

            const next = known.get(current);

            if (!next) {
                fail('星号判据所需的前项 G 尚未确定。');
            }

            current = next;
        }

        // 列末不是根列中的项。
        return false;
    }

    function scan(request, index, tick, known, goals) {
        const T = request.col;
        const R = request.parent;

        const r = index.info.get(R).address;
        const t = request.owner.address;

        const matched = [];

        let ir = 0;
        let it = 0;
        let goal;

        if (goals) {
            if (!goals.has(request.node)) {
                fail('项缺少 true g。');
            }

            goal = goals.get(request.node);

            const owner = Array.isArray(goal)
                ? goal
                : index.info.get(goal)?.col;

            if (owner !== R) {
                fail('true g 不属于该项的父列。');
            }
        }

        while (true) {
            tick();

            const target = T[it];
            const root = R[ir];

            if (!target) {
                fail('扫描目标丢失。');
            }

            const final = target === request.node;

            if (
                final &&
                goals &&
                goal !== (root || R)
            ) {
                if (
                    !root ||
                    position(goal, index) < position(root, index)
                ) {
                    fail(
                        '第 ' +
                        request.i +
                        ' 项的扫描已经越过 true g。'
                    );
                }

                return {
                    insert: {
                        root,
                        target,
                        r,
                        t,
                    },
                    matched,
                    forced: true,
                };
            }

            if (!root) {
                if (final) {
                    return {
                        G: R,
                        matched,
                        event: 'rootEmpty',
                    };
                }

                it++;
                continue;
            }

            const both = allStarredToRoot(
                target,
                R,
                request,
                index,
                known,
                tick
            );

            if (both) {
                matched.push([root, target]);
            }

            if (final) {
                return {
                    G: root,
                    matched,
                    event: both ? 'both' : 'targetOnly',
                };
            }

            if (both) ir++;
            it++;
        }
    }

    function inspect(input, tick = budget()) {
        validate(input);

        if (input === LIMIT) {
            fail('请先展开 Limit。');
        }

        const index = indexTree(input, tick);
        const goals = new Map();
        const scans = new Map();

        for (const u of index.entries) {
            const s = scan(u, index, tick, goals);

            if (s.insert) {
                fail(
                    '第 ' +
                    u.i +
                    ' 项计算 G 时出现 rootOnly；输入不满足 BLBMS 条件。'
                );
            }

            goals.set(u.node, s.G);
            scans.set(u.node, s);
        }

        return {
            index,
            goals,
            scans,
        };
    }

    /*
     * both 配对的完整附高对应用于迁移 true g。
     * 形状核验不参与 both 的判定。
     */
function addPair(map, a, b, tick) {
    tick();

    // both 只确定这两个项本身的对应。
    // 附高可能包含额外的真实补全项，不能按位置递归配对。
    // 附高内部的引用由实际复制过程建立的映射处理。
    map.set(a, b);
}

    function realComplete(expr, goals, tick) {
        let insertions = 0;
        let forcedInsertions = 0;

        while (true) {
            const index = indexTree(expr, tick);
            const known = new Map();

            let changed = false;

            /*
             * 每次修改后重建索引，从左往右重新检查，
             * 避免附高变化使旧扫描失效。
             */
            for (const u of index.entries) {
                const s = scan(
                    u,
                    index,
                    tick,
                    known,
                    goals
                );

                if (!s.insert) {
                    known.set(u.node, s.G);
                    continue;
                }

                const {
                    root,
                    target,
                    r,
                    t,
                } = s.insert;

                const map = new Map();
                const copied = [];

                for (const [a, b] of s.matched) {
                    addPair(map, a, b, tick);
                }

                map.set(u.parent, u.col);

                let allocated = 1;

                function copyHeight(h) {
                    return h.map(col => {
                        tick();
                        allocated += 2;

                        const out = [];

                        map.set(col, out);

                        for (const e of col) {
                            tick();
                            allocated++;

                            if (
                                index.nodes.length + allocated >
                                CONFIG.maxNodes
                            ) {
                                fail('真实补全超过节点数量上限。');
                            }

                            const z = {
                                value: e.value >= r
                                    ? e.value + t - r
                                    : e.value,
                                starred: !!e.starred,
                                height: [],
                            };

                            map.set(e, z);
                            copied.push([e, z]);

                            z.height = copyHeight(e.height);
                            out.push(z);
                        }

                        return out;
                    });
                }

                const added = {
                    value: u.node.value,
                    starred: true,
                    height: [],
                };

                map.set(root, added);

                added.height = copyHeight(root.height);

                u.col.splice(
                    u.col.indexOf(target),
                    0,
                    added
                );

                goals.set(added, root);

                for (const [source, dest] of copied) {
                    const old = goals.get(source);

                    if (!old) {
                        fail('补入附高的源项缺少 true g。');
                    }

                    goals.set(dest, map.get(old) || old);
                }

                insertions++;

                if (s.forced) {
                    forcedInsertions++;
                }

                changed = true;
                break;
            }

            if (changed) continue;

            /*
             * 不带强制条件重算 G，
             * 验证输出本身的 G 与 true g 一致。
             */
            const check = inspect(expr, tick);

            for (const u of check.index.entries) {
                if (
                    check.goals.get(u.node) !==
                    goals.get(u.node)
                ) {
                    fail('补全结束后 G 与 true g 不一致。');
                }
            }

            return {
                expr,
                insertions,
                forcedInsertions,
                deferredChecks: 0,
                goals,
                index: check.index,
            };
        }
    }

    function ordinary(input, n, original, levels, tick) {
        const {
            index,
            goals,
            scans,
        } = original;

        const depth = levels.length - 1;
        const terminal = last(levels);

        const T = last(terminal.expr);
        const tail = last(T);

        const r = tail.value;
        const t = terminal.base + terminal.expr.length - 1;
        const distance = t - r;

        const rd = levels.findIndex(
            z => r < z.base + z.expr.length
        );

        if (rd < 0) {
            fail('无法定位根列。');
        }

        const rootExpr = levels[rd].expr;
        const ri = r - levels[rd].base;

        const R = rootExpr[ri];
        const relativeDepth = depth - rd;

        const terminalScan = scans.get(tail);
        const rootG = terminalScan.G;

        const ir = Array.isArray(rootG)
            ? R.length
            : R.indexOf(rootG);

        const paired = new Map();

        for (const [a, b] of terminalScan.matched) {
            if (b !== tail) {
                addPair(paired, a, b, tick);
            }
        }

        const copies = new Map();
        const created = [];

        let allocated = 0;

        function allocate(count = 1) {
            tick();
            allocated += count;

            if (allocated > CONFIG.maxNodes) {
                fail('一般展开超过节点数量上限。');
            }
        }

        function remember(source, k, dest) {
            let m = copies.get(source);

            if (!m) {
                m = new Map();
                copies.set(source, m);
            }

            if (m.has(k) && m.get(k) !== dest) {
                fail('复制对应关系冲突。');
            }

            m.set(k, dest);
        }

        function entry(
            e,
            k,
            value,
            d = -1,
            replacement = []
        ) {
            allocate();

            const z = {
                value,
                starred: !!e.starred,
                height: [],
            };

            remember(e, k, z);
            created.push([e, k, z]);

            z.height = copy(
                e.height,
                k,
                d,
                replacement
            );

            return z;
        }

        function copy(
            h,
            k,
            d = -1,
            replacement = []
        ) {
            const out = [];

            for (let c = 0; c < h.length; c++) {
                tick();

                if (d === 0 && c === h.length - 1) {
                    out.push(...replacement);
                    continue;
                }

                allocate(2);

                const col = [];
                remember(h[c], k, col);

                for (let j = 0; j < h[c].length; j++) {
                    const e = h[c][j];

                    const next =
                        d > 0 &&
                        c === h.length - 1 &&
                        j === h[c].length - 1
                            ? d - 1
                            : -1;

                    const value = e.value >= r
                        ? e.value + k * distance
                        : e.value;

                    col.push(entry(
                        e,
                        k,
                        value,
                        next,
                        replacement
                    ));
                }

                out.push(col);
            }

            return out;
        }

        let accumulated = [];

        for (let k = n; k > 0; k--) {
            allocate(2);

            const col = [];

            /*
             * 同一新列既是 T 的第 k-1 份，
             * 也是 R 的第 k 份减一余部。
             */
            remember(T, k - 1, col);
            remember(R, k, col);

            for (const e of T.slice(0, -1)) {
                const value = e.value >= r
                    ? e.value + (k - 1) * distance
                    : e.value;

                col.push(entry(e, k - 1, value));
            }

            const ancestor =
                ri === rootExpr.length - 1;

            if (ancestor && ir === R.length) {
                fail('祖先根列的减一余部为空。');
            }

            for (let j = ir; j < R.length; j++) {
                const d =
                    ancestor && j === R.length - 1
                        ? relativeDepth - 1
                        : -1;

                col.push(entry(
                    R[j],
                    k,
                    R[j].value,
                    d,
                    accumulated
                ));
            }

            accumulated = ancestor
                ? [col]
                : [
                    col,
                    ...copy(
                        rootExpr.slice(ri + 1),
                        k,
                        relativeDepth,
                        accumulated
                    ),
                ];
        }

        const expr = copy(
            input,
            0,
            depth,
            accumulated
        );

        const newGoals = new Map();

        const rootPos = index.info.get(R).i;
        const gPos = position(rootG, index);

        const rules = {
            original: 0,
            before: 0,
            after: 0,
            paired: 0,
        };

        function resolve(source, k) {
            const dest = copies.get(source)?.get(k);

            if (!dest) {
                fail(
                    'true g 的第 ' +
                    k +
                    ' 份复制对应项不存在。'
                );
            }

            return dest;
        }

        for (const [source, k, dest] of created) {
            tick();

            const g = goals.get(source);
            const p = position(g, index);

            let next;

            if (k === 0) {
                next = resolve(g, 0);
                rules.original++;
            } else if (p < rootPos) {
                next = resolve(g, 0);
                rules.before++;
            } else if (p >= gPos) {
                next = resolve(g, k);
                rules.after++;
            } else {
                const partner = paired.get(g);

                if (!partner) {
                    fail('根项之前的 true g 没有相应的 both 配对项。');
                }

                next = resolve(partner, k - 1);
                rules.paired++;
            }

            newGoals.set(dest, next);
        }

        validate(expr);

        const raw = clone(expr, tick);

        return {
            kind: 'ordinary',
            raw,
            rules,
            ...realComplete(expr, newGoals, tick),
        };
    }

    function special(input, n, original, tail, tick) {
        const {
            index,
            goals,
        } = original;

        const specialPivot = index.info.get(tail).i;
        const owner = index.info.get(tail).col;

        const count =
            n + (owner.length === 1 ? 1 : 0);

        const copies = new Map();
        const created = [];

        let allocated = 0;

        function allocate(count = 1) {
            tick();
            allocated += count;

            if (allocated > CONFIG.maxNodes) {
                fail('特殊展开超过节点数量上限。');
            }
        }

        function remember(source, k, dest) {
            let m = copies.get(source);

            if (!m) {
                m = new Map();
                copies.set(source, m);
            }

            if (m.has(k)) {
                fail('特殊展开的复制对应关系冲突。');
            }

            m.set(k, dest);
        }

        function entry(source, k, trim = false) {
            allocate();

            const dest = {
                value: source.value,
                starred: !!source.starred,
                height: [],
            };

            remember(source, k, dest);
            created.push([source, k, dest]);

            dest.height = copy(
                trim
                    ? source.height.slice(0, -1)
                    : source.height,
                k
            );

            return dest;
        }

        function copy(h, k) {
            return h.map(sourceCol => {
                allocate(2);

                const col = [];
                remember(sourceCol, k, col);

                for (const source of sourceCol) {
                    if (source === tail) {
                        /*
                         * 0 号是保留前缀；
                         * 1,...,count 是截去末尾空列后的副本。
                         */
                        for (let j = 1; j <= count; j++) {
                            col.push(entry(source, j, true));
                        }
                    } else {
                        col.push(entry(source, k));
                    }
                }

                return col;
            });
        }

        const expr = copy(input, 0);
        const newGoals = new Map();

        const rules = {
            original: 0,
            before: 0,
            after: 0,
        };

        function resolve(source, k) {
            const dest = copies.get(source)?.get(k);

            if (!dest) {
                fail(
                    '特殊展开中 true g 的第 ' +
                    k +
                    ' 份对应对象不存在。'
                );
            }

            return dest;
        }

        for (const [source, k, dest] of created) {
            tick();

            const g = goals.get(source);

            if (!g) {
                fail('特殊展开源项缺少 true g。');
            }

            let next;

            if (k === 0) {
                next = resolve(g, 0);
                rules.original++;
            } else if (
                position(g, index) < specialPivot
            ) {
                next = resolve(g, 0);
                rules.before++;
            } else {
                next = resolve(g, k);
                rules.after++;
            }

            newGoals.set(dest, next);
        }

        validate(expr);

        const raw = clone(expr, tick);
        const rawIndex = indexTree(expr, tick);

        const rawTrueG = rawIndex.entries.map(u => ({
            i: u.i,
            G: position(newGoals.get(u.node), rawIndex),
        }));

        return {
            kind: 'special',
            specialPivot,
            raw,
            rawTrueG,
            rules,
            ...realComplete(expr, newGoals, tick),
        };
    }

    function expand(input, n) {
        natural(n, '展开指标');

        if (n > CONFIG.maxIndex) {
            fail('展开指标超过上限。');
        }

        const tick = budget();

        function simple(expr, kind) {
            const check = inspect(expr, tick);

            return {
                expr,
                kind,
                insertions: 0,
                forcedInsertions: 0,
                ...check,
            };
        }

        if (input === LIMIT) {
            return simple(infinityFS(n), 'limit');
        }

        validate(input);

        // 防止去星操作修改调用者传入的矩阵。
        input = clone(input, tick);

        const before = indexTree(input, tick);
        const unstarred = [];
        const tailPath = [];

        let branch = input;

        while (
            branch.length &&
            last(branch).length
        ) {
            tick();

            const end = last(last(branch));

            tailPath.push(end);
            branch = end.height;
        }

        for (const end of tailPath.reverse()) {
            if (end.starred) {
                unstarred.push(before.info.get(end).i);
            }

            end.starred = false;
        }

        const original = inspect(input, tick);

        if (!input.length) {
            return {
                ...simple([], 'zero'),
                unstarred,
            };
        }

        const levels = [];

        let cur = input;
        let base = 0;

        while (cur.length && last(cur).length) {
            levels.push({
                expr: cur,
                base,
            });

            base += cur.length;
            cur = last(last(cur)).height;
        }

        if (!levels.length) {
            return {
                ...simple(
                    clone(input.slice(0, -1), tick),
                    'successor'
                ),
                unstarred,
            };
        }

        const tailEntry =
            last(last(last(levels).expr));

        if (
            tailEntry.height.length > 0 &&
            last(tailEntry.height).length === 0
        ) {
            return {
                ...special(
                    input,
                    n,
                    original,
                    tailEntry,
                    tick
                ),
                unstarred,
            };
        }

        return {
            ...ordinary(
                input,
                n,
                original,
                levels,
                tick
            ),
            unstarred,
        };
    }

    function FS(input, n) {
        return expand(input, n).expr;
    }

    function traceFS(input, n) {
        const z = expand(input, n);

        return {
            expr: z.expr,
            kind: z.kind,
            raw: z.raw,
            rules: z.rules,
            specialPivot: z.specialPivot,
            rawTrueG: z.rawTrueG,
            unstarred: z.unstarred || [],
            insertions: z.insertions,
            forcedInsertions: z.forcedInsertions,
            deferredChecks: z.deferredChecks || 0,
            trueG: z.index.entries.map(u => ({
                i: u.i,
                G: position(
                    z.goals.get(u.node),
                    z.index
                ),
                starred: !!u.node.starred,
            })),
        };
    }

    function FSShort(x, n) {
        natural(n, '展开指标');

        if (
            x === LIMIT ||
            !isLimit(x) ||
            n === 0
        ) {
            return FS(x, n);
        }

        const zero = FS(x, 0);
        const one = FS(x, 1);
        const tick = budget();

        let cut = one;

        while (true) {
            tick();

            const next = FS(cut, 0);

            if (compare(next, zero) <= 0) {
                break;
            }

            cut = next;
        }

        return n === 1
            ? cut
            : FS(
                x,
                n - (compare(cut, one) !== 0 ? 1 : 0)
            );
    }

    /*
     * 矩阵主显示：
     * 空列写作 (0)，空矩阵写作 0。
     * nativeDisplay 保留此前 () 的调试输出格式。
     */
    function display(input, mode = 'plain') {
        if (input === LIMIT) {
            return mode === 'latex'
                ? '\\mathrm{Limit}'
                : 'Limit';
        }

        if (!input.length) return '0';

        function render(x) {
            return x.map(col => {
                if (!col.length) return '(0)';

                return (
                    '(' +
                    col.map(e => {
                        const value = itemLabel(e, mode);

                        if (!e.height.length) {
                            return value;
                        }

                        const height = render(e.height);

                        if (mode === 'html') {
                            return (
                                value +
                                '<sup>' +
                                height +
                                '</sup>'
                            );
                        }

                        if (mode === 'latex') {
                            return value + '^{' + height + '}';
                        }

                        return value + '^' + height;
                    }).join(',') +
                    ')'
                );
            }).join('');
        }

        return render(input);
    }

    /*
     * 标记层级沿 G 链计算。
     * 内部 value 从 0 开始存储，显示时统一加 1。
     */
    function toLayer(input) {
        if (input === LIMIT) return LIMIT;

        const tick = budget();

        const {
            index,
            goals,
        } = inspect(input, tick);

        const values = new Map();

        for (const u of index.entries) {
            tick();

            const g = goals.get(u.node);

            if (Array.isArray(g)) {
                values.set(u.node, 0);
            } else {
                const value = values.get(g);

                if (value === undefined) {
                    fail('标记层级的 G 依赖尚未定义。');
                }

                values.set(u.node, value + 1);
            }
        }

        function convert(x) {
            return x.map(col => {
                tick();

                return col.map(e => {
                    tick();

                    return {
                        value: values.get(e),
                        starred: !!e.starred,
                        height: convert(e.height),
                    };
                });
            });
        }

        return convert(input);
    }

    function layerDisplay(input, mode = 'plain') {
        return display(toLayer(input), mode);
    }

    function analyze(input) {
        if (input === LIMIT) {
            return {
                limit: true,
                rows: [],
                issues: [],
            };
        }

        const {
            index,
            scans,
        } = inspect(input);

        const rows = [];
        const issues = [];
        const tick = budget();

        for (const u of index.nodes) {
            tick();

            if (u.i === 0) continue;

            if (u.kind === 'columnEnd') {
                rows.push({
                    i: u.i,
                    kind: 'columnEnd',
                    A: [u.i],
                    l: 0,
                    column: u.owner.i,
                });

                continue;
            }

            if (u.kind === 'column') {
                const t = u.owner === null
                    ? null
                    : index.info.get(u.owner).i;

                rows.push({
                    i: u.i,
                    kind: t === null
                        ? 'outerColumn'
                        : 'heightColumn',
                    A: t === null
                        ? [u.i]
                        : [t, u.i],
                    l: t === null ? 0 : 1,
                });

                continue;
            }

            const s = scans.get(u.node);
            const rootInfo = index.info.get(u.parent);

            const r = rootInfo.i;
            const t = u.owner.i;

            const fallback = Array.isArray(s.G);

            /*
             * 缺失的 G(i) 指向实际父列的列末，
             * 不再取父列的下一列。
             */
            const G = position(s.G, index);
            const L = G - r + 1;

            const left = Array.from(
                { length: L },
                (_, k) => {
                    tick();
                    return r + k;
                }
            );

            const right = [t];

            for (const pair of s.matched) {
                const v = index.info.get(pair[1]);

                /*
                 * i 在末尾统一加入；
                 * 这里只计 i 之前的配对项及其完整附高。
                 */
                if (v.i >= u.i) continue;

                for (let j = v.i; j < v.end; j++) {
                    tick();
                    right.push(j);
                }
            }

            right.push(u.i);

            // 列末独立编号，不再折叠两半之间的 t。
            const A = left.concat(right);
            const l = L;

            const row = {
                i: u.i,
                kind: 'entry',
                A,
                l,
                r,
                t,
                G,
                fallback,
                event: s.event,
                starred: !!u.node.starred,
            };

            rows.push(row);

            if (right.length !== L) {
                issues.push({
                    i: u.i,
                    code: 'HALF_LENGTH',
                    expected: L,
                    actual: right.length,
                    message:
                        '第 ' +
                        u.i +
                        ' 行：前半长度 ' +
                        L +
                        '，按列举规则得到的后半长度 ' +
                        right.length +
                        '。',
                });
            }
        }

        return {
            rows,
            issues,
        };
    }

    const cache = new Map();

    function resultFor(x) {
        const key =
            JSON.stringify(CONFIG) +
            '|' +
            nativeDisplay(x);

        if (cache.has(key)) {
            return cache.get(key);
        }

        const result = analyze(x);

        if (cache.size >= 16) {
            cache.delete(cache.keys().next().value);
        }

        cache.set(key, result);

        return result;
    }

    function escapeHTML(s) {
        return String(s).replace(
            /[&<>"']/g,
            c => ({
                '&': '&amp;',
                '<': '&lt;',
                '>': '&gt;',
                '"': '&quot;',
                "'": '&#39;',
            })[c]
        );
    }

    function iblpDisplay(x, mode = 'plain') {
        if (x === LIMIT) {
            return mode === 'latex'
                ? '\\mathrm{Limit}'
                : 'Limit';
        }

        if (!x.length) return '0';

        const result = resultFor(x);

        if (!result.rows.length) {
            return '[]';
        }

        let text = result.rows.map(row => {
            const a = row.A.join(',');

            const mark = row.starred
                ? (
                    mode === 'latex'
                        ? '^{\\ast}'
                        : '*'
                )
                : '';

            let body;

            if (mode === 'html') {
                body =
                    '(' +
                    a +
                    ')<sub>' +
                    row.l +
                    '</sub>';
            } else if (mode === 'latex') {
                body =
                    '\\left(' +
                    a +
                    '\\right)_{' +
                    row.l +
                    '}';
            } else {
                body = '(' + a + ')' + row.l;
            }

            return body + mark;
        }).join('');

        if (
            mode === 'html' &&
            result.issues.length
        ) {
            const title = result.issues
                .map(x => x.message)
                .join('\n');

            text +=
                ' <span title="' +
                escapeHTML(title) +
                '" aria-label="长度条件不符">⚠</span>';
        }

        return text;
    }

    const API = {
        CONFIG,
        LIMIT,
        parse,
        nativeDisplay,
        display,
        toLayer,
        layerDisplay,
        iblpDisplay,
        analyze,
        inspect,
        compare,
        isLimit,
        FS,
        FSShort,
        traceFS,
        infinityFS,
        validate,
    };

    if (
        typeof module !== 'undefined' &&
        module.exports
    ) {
        module.exports = API;
    }

    if (typeof register_notation === 'function') {
        register_notation({
            id: 'blbms-v2',
            name: 'BLBMS version 2（星号规则）',
            simple_name: 'BLBMS v2*',
            description:
                '按 G 链上的星号区分 both 与 targetOnly；' +
                '复制保星，补入项加星，展开前去掉末项及外部项星号。',

            display: {
                plain: x => display(x),
                html: x => display(x, 'html'),
                latex: x => display(x, 'latex'),
                from_display: parse,
                name: {
                    id: 'display.index',
                },
            },

            display_equiv: {
                layer: {
                    plain: x => layerDisplay(x),
                    html: x => layerDisplay(x, 'html'),
                    latex: x => layerDisplay(x, 'latex'),
                    name: {
                        id: 'display.layer',
                    },
                },

                iblp: {
                    plain: x => iblpDisplay(x),
                    html: x => iblpDisplay(x, 'html'),
                    latex: x => iblpDisplay(x, 'latex'),
                    name: 'iblp（列末）',
                },
            },

            is_limit: isLimit,
            compare,
            FS,
            FS_short: FSShort,
            init: () => [LIMIT, []],
            debug: API,
        });
    }
})();