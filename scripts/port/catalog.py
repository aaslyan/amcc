#!/usr/bin/env python3
"""Build docs/port/catalog.tsv: every amc generated function (OpenACR's
data/amcdb/tfunc.ssim), how many fields of the dmmeta corpus use its reftype,
and what AMCC does with it today (proved / emitted / todo).

    scripts/port/catalog.py OPENACR_DIR > docs/port/catalog.tsv

AMCC's status comes from Amcc/Gen/Statements.lean: a function named in a
`<kind>Specs` table has a call specification (proved); one named only in a
`<kind>Ops` table is emitted. Reftypes whose functions are not in those tables
(Tpool, Inlary, Ptr, Tary's ops) are listed in EXTRA below. The script decides
nothing else; the cards (docs/port/cards/) decide what is in scope.
"""
import collections
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]

# Statements.lean table prefix -> amc reftype.
TABLES = {"llist": "Llist", "rbtree": "Rbtree", "tpool": "Tpool", "bheap": "Bheap",
          "thash": "Thash", "ohash": "Thash", "tary": "Tary"}

# Functions emitted or proved outside the tables (from Gen/Seq.lean and the
# *Proof.lean files): reftype -> (emitted, proved).
EXTRA = {
    "Tpool": ({"AllocMaybe", "Alloc", "Delete", "Reserve"}, {"AllocMaybe", "Alloc", "Delete", "Reserve"}),
    "Tary": ({"Alloc", "Reserve", "AbsReserve", "qFind", "N"}, set()),
    "Inlary": ({"qFind", "N"}, {"qFind"}),
    "Ptr": ({"Get", "Set"}, {"Get", "Set"}),
    "Upptr": ({"Get", "Set"}, {"Get", "Set"}),
    "Val": ({"Get", "Set"}, {"Get", "Set"}),
    "Atree": (set(), set()),
}

# Order of work: reftypes by need (strings, FIX, general apps), then by use.
TIER = {"Smallstr": 1, "Varlen": 1, "Fbuf": 1, "Lary": 2, "Ptrary": 2, "Llist": 2, "Thash": 2,
        "Base": 3, "Bitfld": 3, "Bheap": 3, "Tary": 3, "Tpool": 3, "Inlary": 3, "Ptr": 3, "Upptr": 3,
        "Val": 3, "Pkey": 3, "Atree": 4, "Lpool": 4, "Cppstack": 4, "Charset": 4, "Count": 4}


def amcc_status():
    text = (ROOT / "Amcc/Gen/Statements.lean").read_text()
    emitted, proved = collections.defaultdict(set), collections.defaultdict(set)
    for m in re.finditer(r"^def (\w+?)(Ops|Specs) [^\n]*\n((?:  .*\n)+)", text, re.M):
        kind, which, body = m.group(1), m.group(2), m.group(3)
        rt = TABLES.get(kind)
        if rt is None:
            continue
        for name in re.findall(r'\(\s*"(\w+)"', body):
            base = re.sub(r"(_\w+|Reserved)$", "", name)
            (proved if which == "Specs" else emitted)[rt].add(base)
            if which == "Specs":
                emitted[rt].add(base)
    for rt, (e, p) in EXTRA.items():
        emitted[rt] |= e
        proved[rt] |= p
    return emitted, proved


def main(openacr):
    openacr = pathlib.Path(openacr)
    uses = collections.Counter(re.findall(r"reftype:(\w+)", (openacr / "data/dmmeta/field.ssim").read_text()))
    emitted, proved = amcc_status()
    print("tier\treftype\tfunction\tcorpus_fields\tamcc\tcard\tamc_comment")
    rows = []
    for line in (openacr / "data/amcdb/tfunc.ssim").read_text().splitlines():
        m = re.match(r'amcdb\.tfunc\s+tfunc:(\w+)\.(\w+).*comment:"(.*)"', line)
        if not m:
            continue
        rt, fn, comment = m.groups()
        st = "proved" if fn in proved[rt] else "emitted" if fn in emitted[rt] else "todo"
        rows.append((TIER.get(rt, 5), rt, fn, uses[rt], st, "", comment.replace("\t", " ")))
    rows.sort(key=lambda r: (r[0], -r[3], r[1], r[2]))
    for r in rows:
        print("\t".join(str(x) for x in r))


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else pathlib.Path.home() / "openacr")
