"""List the source uses relevant to compiler.md. A text audit, not a Lean build."""
import re
from pathlib import Path

base = Path(__file__).resolve().parents[2] / "tmp/refs" / "WO-PTO-Lean" / "OneYTruth" / "WeakTR"
boundary = {"SupplyLine", "Readout"}
graph = {}


def visit(name):
    if name in graph or name in boundary:
        return
    text = (base / (name + ".lean")).read_text(encoding="utf8")
    graph[name] = (set(re.findall(r"^import OneYTruth\.WeakTR\.(\w+)", text, re.M)), text)
    for prior in graph[name][0]:
        visit(prior)


visit("WeakUpper")
assert {k for k, (imports, _) in graph.items() if imports & boundary} == {"World"}
assert graph["World"][0] == boundary
run_files = {n: s for n, (_, s) in graph.items() if "namespace Run" in s}
for n, (imports, txt) in graph.items():
    if n not in run_files:
        assert not (imports & run_files.keys())
        assert not re.search(r"\b(?:Carry|Usable|Landing|Batch|Span|FullEdge|Stopper|Gate)\b", txt)
assert len(run_files) >= 80
for name in ("Price", "SupplyLine"):
    run_files[name] = (base / (name + ".lean")).read_text(encoding="utf8")


def find(pattern):
    return sorted((name, i, line.strip()) for name, s in run_files.items()
                  for i, line in enumerate(s.splitlines(), start=1)
                  if re.search(pattern, line) and not line.lstrip().startswith(("/-", "#print", "--")))


def uses(pattern):
    return {n for n, i, l in find(pattern)}


checks = {
    "native final rank": (r"\b(?:GeneratedExpr|History\.exact_rank|terms_strict|term_lt)\b", {"World"}),
    "batch height field": (r"\.heights\b", set()),
    "negative ticket fields": (r"\.(?:skipped|missed|bypass)\b", {"Landing"}),
    "special high fee": (r"\.gate\.receive\b", {"Span"}),
    "Span occurrences": (r"\bSpan\b", {"Span", "ChoiceName", "Choose", "Layout"}),
    "entry construction": (r"\b(?:launch|firstTest)\b", {"OpenGate", "FirstRequest"}),
    "primitive issue": (r":= issue ", {"Receipt"}),
    "primitive wake": (r":= wake ", {"Receipt", "RequestChild"}),
    "primitive bounce": (r":= bounce ", {"Receipt"}),
    "primitive batch": (r":= batch ", {"Reserve", "Release"}),
    "primitive split": (r":= split_at ", {"Post", "Separator"}),
    "primitive door": (r":= enter ", {"World"}),
    "initial supply": (r"2\*[Dd]\+[34]", {"Setup", "Layout", "CompleteBook"}),
    "readout conclusions": (r"rho point", {"World", "Setup", "Basics", "CompleteBook", "WeakUpper"}),
}
print(f"Scanned {len(graph)} files upstream of the boundary, including {len(run_files)-2} Run files")
for label, (pattern, expected) in checks.items():
    print(label, " ".join(f"{n}.{i}" for n, i, l in find(pattern)) or "[absent]")
    assert uses(pattern) == expected, (label, uses(pattern), expected)
print("Source call-site checks passed. No type checking was performed.")
