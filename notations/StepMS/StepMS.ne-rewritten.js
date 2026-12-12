// StepMS —— 阶梯矩阵，ne-rewritten 自定义记号脚本。
// 把本文件完整内容导入 NER 的“自定义记号”即可。定义见 definition.zh-CN.md，参考实现见 open_stepms.py。
// 候选记号：良序性未经证明，强度未定位。行号都是自然数时与 BMS 逐项相同。
//
// 式子是列数组；列是“段”的数组，空列是 []；段是 [父, 顶]。
// 父是一个地址（内部从 0 起，显示从 1 起）。顶是一段列，表示这个父用到第几行为止（不含）。
// 地址沿着从最外层走到当前位置的路连续编号：地址为 t 的列，它每一段的顶里的列从 t+1 起编号，
// 所以顶里的列可以指回外面的列，包括所在的列自己。外加顶端用 Infinity 表示。
//
// 显示有三种：
//   指针写法（默认）  (0)(1^(0)(3))(2,1^3)  列用圆括号，空列写 (0)；数字是父的地址；上标是这一段的顶。
//                                          顶只含 k 个空列时写成数字 k，^1 省略。
//   标记层级          (0)(1^(0)(1))(2,1^3)  数字换成这一段的层级（父在同一行的层级加 1），行号为自然数时就是 BMS 的数值。
//                                          只显示，不能输入。
//   显示地址          (0:1)(1^(2:3):2)      指针写法，每一列（包括顶里的列）带上自己的地址。
// 输入：指针写法和显示地址都认，也认 Limit、Limit[3][2] 这样的路径、0，以及自然数（空列个数）。
// 上标可以用 {} 括起来。结构不合法的式子会被拒绝并说明原因。
(function () {
    const LIMIT = Infinity;
    const NAME = 'StepMS';
    const WORK_BUDGET = 400000; // 界面保护，不是数学规则
    const MAX_NUMERAL = 5000;
    let work = 0;

    function spend(n) {
        work += n;
        if (work > WORK_BUDGET) throw Error(NAME + ': 展开规模超出界面预算');
    }

    // ---------- 比较 ----------
    // A 是地址为 a 的列里的顶（a = 0 时是整个式子），B 同理。
    // 指向所在列之前的父按地址比；指向所在列及其之后的按相对偏移比；前一类小于后一类。
    function cmp(A, a, B, b) {
        for (let k = 0; k < A.length && k < B.length; k++) {
            const c = cmpCol(A[k], a, B[k], b);
            if (c) return c;
        }
        return Math.sign(A.length - B.length);
    }

    function cmpCol(X, a, Y, b) {
        let i = 0;
        let j = 0;
        while (i < X.length && j < Y.length) {
            const p = X[i][0];
            const q = Y[j][0];
            const pk = p < a ? 0 : 1;
            const qk = q < b ? 0 : 1;
            if (pk !== qk) return pk > qk ? 1 : -1;
            const pv = pk ? p - a : p;
            const qv = qk ? q - b : q;
            if (pv !== qv) return pv > qv ? 1 : -1;
            const c = cmp(X[i][1], a, Y[j][1], b);
            if (c <= 0) i++;
            if (c >= 0) j++;
        }
        return (i < X.length ? 1 : 0) - (j < Y.length ? 1 : 0);
    }

    function compare(x, y) {
        if (x === LIMIT || y === LIMIT) return (x === LIMIT ? 1 : 0) - (y === LIMIT ? 1 : 0);
        return cmp(x, 0, y, 0);
    }

    // ---------- 展开 ----------
    function shiftCol(col, r, d) {
        if (!d || !col.length) return col;
        spend(col.length);
        return col.map((item) => [item[0] >= r ? item[0] + d : item[0], shiftList(item[1], r, d)]);
    }

    function shiftList(cols, r, d) {
        if (!d) return cols;
        spend(cols.length);
        return cols.map((col) => shiftCol(col, r, d));
    }

    // 去掉不占任何行的段（顶不高于前一段的顶），合并相邻的同父段。
    function fix(col, a) {
        const out = [];
        for (const item of col) {
            const start = out.length ? out[out.length - 1][1] : [];
            if (cmp(item[1], a, start, a) <= 0) continue;
            if (out.length && out[out.length - 1][0] === item[0]) out[out.length - 1] = item;
            else out.push(item);
        }
        return out;
    }

    function expand(A, n) {
        if (!A.length) return A;
        const lists = [A];
        const base = [0];
        const hosts = [];
        for (;;) {
            const cur = lists[lists.length - 1];
            const last = cur[cur.length - 1];
            if (!last.length) break;
            const addr = base[base.length - 1] + cur.length - 1;
            hosts.push(addr);
            lists.push(last[last.length - 1][1]);
            base.push(addr + 1);
        }
        const depth = lists.length - 1;
        if (depth === 0) return A.slice(0, -1); // 最右的空列在最外层：删掉它

        const rho = lists[depth].slice(0, -1); // c 最高一行的行号
        const Lam = lists[depth - 1];
        const ac = hosts[depth - 1];
        const c = Lam[Lam.length - 1];
        const r = c[c.length - 1][0]; // 坏根
        const start = c.length > 1 ? c[c.length - 2][1] : [];
        const cut = c.slice(0, -1).concat(cmp(rho, ac, start, ac) > 0 ? [[r, rho]] : []); // c 在 rho 行以下的部分
        const L = ac - r;
        let j = depth - 1;
        while (base[j] > r) j--;
        const idx = r - base[j];

        const upper = (R) => R.filter((item) => cmp(item[1], r, rho, ac) > 0); // r 在 rho 行及以上的完整的段
        const root = (i, hi) => fix(shiftCol(cut, r, (i - 1) * L).concat(shiftCol(hi, r, i * L)), r + i * L);
        const openCopy = (g, inner, d, addr) => {
            const p = g[g.length - 1][0];
            return fix(shiftCol(g.slice(0, -1), r, d).concat([[p >= r ? p + d : p, inner]]), addr + d);
        };

        function build(i) {
            if (i > n) return [];
            const rest = build(i + 1);
            const d = i * L;
            if (j === depth - 1) {
                // 坏根与 c 在同一层
                const seg = Lam.slice(idx, -1);
                return [root(i, upper(seg[0]))].concat(shiftList(seg.slice(1), r, d), rest);
            }
            let inner = shiftList(Lam.slice(0, -1), r, d).concat(rest); // 最里层
            for (let k = depth - 2; k > j; k--) {
                // 途中被打开的列，由里向外
                const Lk = lists[k];
                inner = shiftList(Lk.slice(0, -1), r, d).concat([openCopy(Lk[Lk.length - 1], inner, d, hosts[k])]);
            }
            const Lj = lists[j];
            const g = Lj[Lj.length - 1];
            if (idx === Lj.length - 1) {
                // 坏根就是被打开的列
                const hi = upper(g.slice(0, -1));
                if (cmp(g[g.length - 1][1], r, rho, ac) > 0) {
                    const lo = shiftCol(cut, r, (i - 1) * L);
                    return [fix(lo.concat(shiftCol(hi, r, d), [[g[g.length - 1][0], inner]]), r + d)];
                }
                return [root(i, hi)].concat(inner);
            }
            return [root(i, upper(Lj[idx]))].concat(shiftList(Lj.slice(idx + 1, -1), r, d), [openCopy(g, inner, d, hosts[j])]);
        }

        let out = Lam.slice(0, -1).concat(build(1));
        for (let k = depth - 2; k >= 0; k--) {
            // 把改动一层层带回外面
            const Lk = lists[k];
            const g = Lk[Lk.length - 1];
            out = Lk.slice(0, -1).concat([fix(g.slice(0, -1).concat([[g[g.length - 1][0], out]]), hosts[k])]);
        }
        return out;
    }

    // 顶端的第 n 项：(0)，(0)(1)，(0)(1^(2))，(0)(1^(2^(3)))，……后一个取一次展开得到前一个。
    function seed(n) {
        if (n === 0) return [[]];
        let top = [[]];
        for (let a = n; a >= 1; a--) top = [[[a - 1, top]]];
        return [[]].concat(top);
    }

    function FS(expr, n) {
        if (!Number.isSafeInteger(n) || n < 0) throw Error('FS index must be a non-negative integer');
        if (expr === LIMIT) return seed(n);
        work = 0;
        return expand(expr, n);
    }

    // ---------- 合法性 ----------
    // 返回第一处不合法的说明；合法则返回 null。
    function check(cols, base) {
        base = base || 0;
        for (let k = 0; k < cols.length; k++) {
            const addr = base + k;
            let prevP = null;
            let prevTop = [];
            for (const item of cols[k]) {
                const p = item[0];
                const top = item[1];
                if (!Number.isSafeInteger(p) || p < 0 || p >= addr) return `地址 ${addr + 1} 的列：父 ${p + 1} 不是更早的列`;
                if (prevP !== null && p >= prevP) return `地址 ${addr + 1} 的列：各段的父没有严格下降`;
                if (!top.length || cmp(top, addr, prevTop, addr) <= 0) return `地址 ${addr + 1} 的列：各段的顶没有严格上升`;
                const inner = check(top, addr + 1);
                if (inner) return inner;
                prevP = p;
                prevTop = top;
            }
        }
        return null;
    }

    // ---------- 显示 ----------
    // mode: 'plain' | 'html' | 'latex'
    const isNumeral = (cols) => cols.every((col) => !col.length);

    function showList(cols, base, mode, marked) {
        let s = '';
        for (let k = 0; k < cols.length; k++) s += showCol(cols[k], base + k, mode, marked);
        return s;
    }

    function showCol(col, addr, mode, marked) {
        const body = col.length ? col.map((item) => item[0] + 1 + showTop(item[1], addr, mode, marked)).join(',') : '0';
        if (!marked) return '(' + body + ')';
        if (mode === 'plain') return '(' + body + ':' + (addr + 1) + ')';
        if (mode === 'html') return '(' + body + ")<sub><span style='color:#888'>" + (addr + 1) + '</span></sub>';
        return '(' + body + ')_{\\color{gray}' + (addr + 1) + '}';
    }

    function showTop(top, addr, mode, marked) {
        if (top.length === 1 && !top[0].length) return '';
        const text = isNumeral(top) ? String(top.length) : showList(top, addr + 1, mode, marked);
        if (mode === 'plain') return '^' + text;
        if (mode === 'html') return '<sup>' + text + '</sup>';
        return '^{' + text + '}';
    }

    const shower = (mode, marked) => (expr) => {
        if (expr === LIMIT) return mode === 'latex' ? '\\mathrm{Limit}' : 'Limit';
        if (!expr.length) return '0';
        return showList(expr, 0, mode, marked);
    };
    const show = shower('plain', false);

    // ---------- 标记层级 ----------
    // 每一段不写父的地址，而写它的层级。一段从第 s 行开始：若父列有第 s 行，
    // 层级 = 父列盖住第 s 行的那一段的层级 + 1；否则为 1。行号都是自然数时就是 BMS 的数值写法。
    // 只供显示；规则仍按地址运行。visible[t] = [地址 t 的列, 它各段的层级]，只保留当前这条路上的列。
    function levelList(cols, base, visible, mode) {
        let s = '';
        for (let k = 0; k < cols.length; k++) {
            const col = cols[k];
            const addr = base + k;
            visible.length = addr;
            const levels = [];
            let start = [];
            for (const item of col) {
                const p = item[0];
                const pcol = visible[p][0];
                const plevels = visible[p][1];
                let lv = 1;
                for (let t = 0; t < pcol.length; t++) {
                    if (cmp(pcol[t][1], p, start, addr) > 0) {
                        lv = plevels[t] + 1;
                        break;
                    }
                }
                levels.push(lv);
                start = item[1];
            }
            visible.push([col, levels]);
            const items = [];
            for (let i = 0; i < col.length; i++) {
                const top = col[i][1];
                if (top.length === 1 && !top[0].length) {
                    items.push(String(levels[i]));
                    continue;
                }
                let text;
                if (isNumeral(top)) text = String(top.length);
                else {
                    text = levelList(top, addr + 1, visible, mode);
                    visible.length = addr + 1;
                }
                items.push(levels[i] + (mode === 'plain' ? '^' + text : mode === 'html' ? '<sup>' + text + '</sup>' : '^{' + text + '}'));
            }
            s += '(' + (items.length ? items.join(',') : '0') + ')';
        }
        return s;
    }

    const levelShower = (mode) => (expr) => {
        if (expr === LIMIT) return mode === 'latex' ? '\\mathrm{Limit}' : 'Limit';
        if (!expr.length) return '0';
        return levelList(expr, 0, [], mode);
    };

    // ---------- 解析 ----------
    const isDigit = (ch) => ch >= '0' && ch <= '9';

    function readNumber(s, pos) {
        let end = pos;
        while (end < s.length && isDigit(s[end])) end++;
        if (end === pos) throw Error(`${NAME}: 这里应当是数字：${s.slice(pos, pos + 12)}`);
        return [Number(s.slice(pos, end)), end];
    }

    function readCols(s, pos) {
        const cols = [];
        while (pos < s.length && s[pos] === '(') {
            pos++;
            const items = [];
            const emptyZero = s[pos] === '0' && (s[pos + 1] === ')' || s[pos + 1] === ':');
            if (emptyZero) pos++;
            else if (s[pos] !== ')' && s[pos] !== ':') {
                for (;;) {
                    let p;
                    [p, pos] = readNumber(s, pos);
                    let top = [[]];
                    if (s[pos] === '^') {
                        pos++;
                        if (s[pos] === '(') [top, pos] = readCols(s, pos);
                        else {
                            let k;
                            [k, pos] = readNumber(s, pos);
                            if (k < 1 || k > MAX_NUMERAL) throw Error(`${NAME}: 上标 ${k} 不在 1 到 ${MAX_NUMERAL} 之间`);
                            top = Array.from({ length: k }, () => []);
                        }
                    }
                    items.push([p - 1, top]);
                    if (s[pos] !== ',') break;
                    pos++;
                }
            }
            if (s[pos] === ':') [, pos] = readNumber(s, pos + 1); // “显示地址”写法里的地址，读掉不用
            if (s[pos] !== ')') throw Error(`${NAME}: 这里应当是 )：${s.slice(pos, pos + 12)}`);
            pos++;
            cols.push(items);
        }
        return [cols, pos];
    }

    function parse(text) {
        const s = String(text)
            .replace(/\\mathrm\{Limit\}/g, 'Limit')
            .replace(/_\{\\color\{gray\}\d+\}/g, '')
            .replace(/[{}\s]/g, '');
        if (s === '' || s === '0') return [];
        if (/^\d+$/.test(s)) {
            if (Number(s) > MAX_NUMERAL) throw Error(NAME + ': 太长了');
            return Array.from({ length: Number(s) }, () => []); // 自然数 = 空列个数
        }
        const path = s.match(/^limit((?:\[\d+\])*)$/i);
        if (path) {
            let g = LIMIT;
            for (const m of path[1].matchAll(/\[(\d+)\]/g)) g = FS(g, Number(m[1]));
            return g;
        }
        const [cols, pos] = readCols(s, 0);
        if (pos !== s.length || !cols.length) throw Error(NAME + ': 写法不对，应当是一串圆括号列');
        const bad = check(cols, 0);
        if (bad) throw Error(`${NAME}: 不合法。${bad}`);
        return cols;
    }

    const definition = {
        id: 'stepms-open-v01',
        name: 'StepMS（阶梯矩阵）',
        simple_name: 'StepMS',
        display: {
            plain: show,
            html: shower('html', false),
            latex: shower('latex', false),
            from_display: parse,
            name: '指针写法',
        },
        display_equiv: {
            levels: { plain: levelShower('plain'), html: levelShower('html'), latex: levelShower('latex'), name: '标记层级' }, // 只显示
            marked: {
                plain: shower('plain', true),
                html: shower('html', true),
                latex: shower('latex', true),
                from_display: parse,
                name: '显示地址',
            },
        },
        init: () => [LIMIT, []],
        is_limit: (g) => g === LIMIT || (g.length > 0 && g[g.length - 1].length > 0),
        compare,
        FS,
        FS_alter: FS, // 仓库里其他脚本都带这两项，这里没有别的基本列，指向同一个
        FS_short: FS,
        debug: { expand, seed, parse, show, showLevels: levelShower('plain'), compare, check, cmp },
    };
    register_notation(definition);
})();
