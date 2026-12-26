"""Check the pinned test dependencies. Only --fetch contacts GitHub."""
import argparse
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
CACHE = ROOT / "tmp" / "refs"
TABLE = ("TBMS-1Y-Lean", "1Y-Well-Ordering-Lean")
ALL = TABLE + ("laver-table-results", "ne-rewritten", "WO-PTO-Lean", "IBLP-PTO-Lean")


def git(folder, *args):
    return subprocess.check_output(["git", "-C", str(folder), *args], text=True).strip()


def verify(folder, sha):
    if not (folder / ".git").exists() or git(folder, "rev-parse", "HEAD") != sha:
        raise SystemExit(f"Expected {sha} in {folder}. Existing files left untouched.")
    if git(folder, "status", "--porcelain", "--untracked-files=no"):
        raise SystemExit(f"Tracked changes in {folder}. Existing files left untouched.")


def fetch(record, folder):
    repo, sha = record["repo"], record["commit"]
    if not re.fullmatch(r"[\w.-]+/[\w.-]+", repo) or not re.fullmatch("[0-9a-f]{40}", sha):
        raise ValueError(record)
    CACHE.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=CACHE) as tmp:
        path = Path(tmp) / "checkout"
        path.mkdir()
        git(path, "init", "-q")
        git(path, "fetch", "--no-tags", "--depth=1", f"https://github.com/{repo}.git", sha)
        git(path, "-c", "core.autocrlf=false", "checkout", "-q", "--detach", sha)
        verify(path, sha)
        path.rename(folder)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("group", choices=("table", "all"), nargs="?", default="table")
    parser.add_argument("--fetch", action="store_true", help="fetch missing checkouts only")
    args = parser.parse_args()
    sources = {r["dir"]: r for r in json.loads((ROOT / "sources.json").read_text(encoding="utf8"))}
    missing = []
    for name in TABLE if args.group == "table" else ALL:
        folder = CACHE / name
        record = sources[name]
        if not folder.exists():
            if not args.fetch:
                missing.append(name)
                continue
            fetch(record, folder)
        verify(folder, record["commit"])
        print(name, record["commit"])
    if missing:
        raise SystemExit("Missing " + ", ".join(missing) + ". To download, use --fetch " + args.group)


if __name__ == "__main__":
    main()
