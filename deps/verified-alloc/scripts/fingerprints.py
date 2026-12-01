#!/usr/bin/env python3
"""Statement fingerprints for the laws (docs/fingerprints.txt).

Each top-level declaration of Valloc/Contract.lean, and each field of the
`Heap` and `Pool` classes, gets a hash of its statement text (comments and
whitespace removed). `--write` regenerates the file; `--check` (default)
fails if a statement changed. A change to a law is a decision: record it in
docs/CONTRACT.md, then run with --write.
"""
import hashlib
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Valloc" / "Contract.lean"
OUT = ROOT / "docs" / "fingerprints.txt"


def strip_comments(text: str) -> str:
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    return re.sub(r"--[^\n]*", "", text)


def norm(text: str) -> str:
    return " ".join(text.split())


def entries(text: str):
    text = strip_comments(text)
    blocks = re.split(r"\n(?=(?:def|structure|class|theorem|abbrev|instance|inductive) )", text)
    for b in blocks:
        m = re.match(r"(def|structure|class|theorem|abbrev|instance|inductive) ([A-Za-z0-9_.]+)", b)
        if not m:
            continue
        kind, name = m.groups()
        if kind == "class":
            head, _, body = b.partition(" where")
            yield name, norm(head)
            fields = re.split(r"\n  (?=[A-Za-z_][A-Za-z0-9_]* *:)", body)
            for f in fields:
                fm = re.match(r"\s*([A-Za-z_][A-Za-z0-9_]*) *:", f)
                if fm:
                    yield f"{name}.{fm.group(1)}", norm(f)
        elif kind == "theorem":
            stmt = b.split(":=", 1)[0]
            yield name, norm(stmt)
        else:
            yield name, norm(b)


def compute() -> str:
    lines = []
    for name, stmt in entries(SRC.read_text()):
        h = hashlib.sha256(stmt.encode()).hexdigest()[:16]
        lines.append(f"{name} {h}")
    return "\n".join(lines) + "\n"


def main() -> int:
    mode = sys.argv[1] if len(sys.argv) > 1 else "--check"
    cur = compute()
    if mode == "--write":
        OUT.write_text(cur)
        return 0
    old = OUT.read_text() if OUT.exists() else ""
    if old != cur:
        a = dict(l.split() for l in old.split("\n") if l)
        b = dict(l.split() for l in cur.split("\n") if l)
        for k in sorted(set(a) | set(b)):
            if a.get(k) != b.get(k):
                print(f"statement changed: {k}")
        print("record the change in docs/CONTRACT.md, then run scripts/fingerprints.py --write")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
