#!/usr/bin/env python3
"""A random schema for the acceptance check (docs/ROUND-1.md, "Acceptance").

    scripts/randschema.py SEED   prints an ssim spec

Drawn from the in-scope reftypes and records: a root holding a pool per row
ctype; row ctypes with a key, scalar fields, up-pointers to earlier row
ctypes, plain pointers (Ptr) and struct-valued fields; an inline array of
two elements (Inlary of a ctype) whose elements own indexes; index fields
(Llist, Rbtree, Thash, Bheap, Tary, Lary, Ptrary) on the root or on a ctype an element
points up to; an xref for every index field,
with a random insertion condition and the up-pointer as its via; inline
strings (Smallstr, rpascal or rightpad) on row ctypes, drawn from a second
stream so that the rest of a seed's schema is as before; byte tails (Varlen)
last on row ctypes, from a third; byte buffers (Fbuf) from a fourth;
`dmmeta.cascdel` on some xref'd lists and chained hashes, from a sixth; bitfields
and a `Ptr` under an xref, from a seventh (card `tier3-small`). Field names
repeat across owners on purpose (amc names owner fields by field name).
"""
import random
import sys


def main():
    seed = int(sys.argv[1])
    rnd = random.Random(seed)
    out = []
    nrows = rnd.randint(1, 4)
    rows = [f"R{i}" for i in range(nrows)]
    scal = {}       # ctype -> [(field, type)]
    ups = {}        # ctype -> [(field, target)]
    fields = []     # (owner, name, arg, reftype, comment)
    attrs = []
    xrefs = []

    out.append('dmmeta.ctype  ctype:Rec  comment:"An appended record"')
    for r in rows:
        out.append(f'dmmeta.ctype  ctype:{r}  comment:"A row ctype"')
    out.append('dmmeta.ctype  ctype:Root  comment:"The root"')
    out.append('dmmeta.ctype  ctype:Pt  comment:"A struct held by value"')
    half = rnd.random() < 0.5
    if half:
        out.append('dmmeta.ctype  ctype:Half  comment:"An element of an inline array of two"')

    fields.append(("Rec", "a", "u64", "Val"))
    fields.append(("Rec", "b", "u32", "Val"))
    fields.append(("Pt", "x", "u64", "Val"))
    fields.append(("Pt", "y", "u8", "Val"))
    if half:
        fields.append(("Half", "w", "u32", "Val"))
        fields.append((rows[0], "half", "Half", "Inlary"))
        attrs.append(f"dmmeta.inlary  field:{rows[0]}.half  min:2  max:2")
    for i, r in enumerate(rows):
        fields.append((r, "id", "u64", "Pkey"))
        scal[r] = [("id", "u64")]
        for k in range(rnd.randint(1, 3)):
            t = rnd.choice(["u64", "u32", "u8", "bool"])
            fields.append((r, f"f{k}", t, "Val"))
            scal[r].append((f"f{k}", t))
        if rnd.random() < 0.3:
            fields.append((r, "pt", "Pt", "Val"))
        if rnd.random() < 0.4:
            fields.append((r, "p_any", rnd.choice(rows), "Ptr"))
        ups[r] = []
        for j in range(i):
            if rnd.random() < 0.6:
                fields.append((r, f"p_{rows[j].lower()}", rows[j], "Upptr"))
                ups[r].append((f"p_{rows[j].lower()}", rows[j]))
        if half and i > 0 and rnd.random() < 0.6:
            fields.append((r, "p_half", "Half", "Upptr"))
            ups[r].append(("p_half", "Half"))

    def ints(r):
        return [f for f, t in scal[r] if t != "bool"]

    def bools(r):
        return [f for f, t in scal[r] if t == "bool"]

    nidx = 0
    srnd0 = random.Random(seed * 104729 + 3)
    for r in rows:
        # owners: the root, and every row ctype `r` points up to
        owners = ["Root"] + [t for _, t in ups[r]]
        for o in owners:
            for _ in range(rnd.randint(0, 2)):
                rt = rnd.choice(["Llist", "Llist", "Rbtree", "Thash", "Bheap"])
                pre = {"Llist": "zd", "Rbtree": "rb", "Thash": "ind", "Bheap": "bh"}[rt]
                name = f"{pre}_{r.lower()}"
                if any(f[0] == o and f[1] == name for f in fields):
                    name = f"{name}{nidx}"
                nidx += 1
                fields.append((o, name, r, rt))
                if rt == "Llist":
                    attrs.append(f"dmmeta.llist  field:{o}.{name}  havetail:Y  havecount:Y")
                elif rt in ("Rbtree", "Bheap"):
                    attrs.append(f"dmmeta.sortfld  field:{o}.{name}  sortfld:{r}.{rnd.choice(ints(r))}")
                elif rt == "Thash":
                    op = "  open:Y" if rnd.random() < 0.5 else ""
                    # card `thash-nonunique`: unique:N for a chained hash, a third of the time
                    # (drawn from the second stream, so the other draws of a seed are unchanged)
                    uq = "N" if not op and srnd0.random() < 1 / 3 else "Y"
                    attrs.append(f"dmmeta.thash  field:{o}.{name}  hashfld:{r}.{rnd.choice(ints(r))}  unique:{uq}{op}")
                conds = ["true", "true"] + [f'"row.{b}"' for b in bools(r)] + [f'"!row.{b}"' for b in bools(r)] \
                    + [f'"row.{x} != 0"' for x in ints(r)]
                cond = rnd.choice(conds)
                via = '""' if o == "Root" else f"{r}.{next(f for f, t in ups[r] if t == o)}"
                xrefs.append(f"dmmeta.xref  field:{o}.{name}  inscond:{cond}  via:{via}")
    if rnd.random() < 0.5:
        fields.append(("Root", "rec", "Rec", "Tary"))
        attrs.append("dmmeta.tary  field:Root.rec  aliased:N")
    for r in rows:
        fields.append(("Root", f"{r.lower()}_pool", r, "Tpool"))
    # card `lary`: level arrays of records, on the root and on a row ctype
    # (a stream of their own, so the other draws of a seed are unchanged)
    lrnd = random.Random(seed * 15485863 + 7)
    if lrnd.random() < 0.5:
        fields.append(("Root", "lrec", "Rec", "Lary"))
    if lrnd.random() < 0.4:
        fields.append((lrnd.choice(rows), "lrec", "Rec", "Lary"))
    # card `tary-rest`: an array of records on a row ctype (`Setary`), from a stream of its own
    trnd = random.Random(seed * 15485863 + 11)
    if trnd.random() < 0.5:
        to = trnd.choice(rows)
        fields.append((to, "trec", "Rec", "Tary"))
        attrs.append(f"dmmeta.tary  field:{to}.trec  aliased:N")
    # card `ptrary-rest`: arrays of row pointers on the root or an owner a row
    # points up to, unique:Y or N, heap-like or not, a unique:Y one under an xref half the time
    # (a stream of their own, so the other draws of a seed are unchanged)
    prnd = random.Random(seed * 104729 + 11)
    for r in rows:
        if prnd.random() < 0.5:
            o = prnd.choice(["Root"] + [t for _, t in ups[r]])
            name = f"c_{r.lower()}"
            uq = prnd.random() < 0.75
            hp = prnd.random()
            heap = uq and hp < 0.3   # heap-like a third of the time (requires unique:Y)
            attrs.append(f"dmmeta.ptrary  field:{o}.{name}  unique:{'Y' if uq else 'N'}  heaplike:{'Y' if heap else 'N'}")
            fields.append((o, name, r, "Ptrary"))
            if uq and prnd.random() < 0.5:
                via = '""' if o == "Root" else f"{r}.{next(f for f, t in ups[r] if t == o)}"
                xrefs.append(f"dmmeta.xref  field:{o}.{name}  inscond:true  via:{via}")
    srnd = random.Random(seed * 7919 + 1)
    xrnd = random.Random(seed * 15485863 + 5)
    for r in rows:
        if srnd.random() < 0.6:
            fields.append((r, "name", "char", "Smallstr"))
            attrs.append(f"dmmeta.smallstr  field:{r}.name  length:{srnd.randint(1, 40)}"
                         "  strtype:rpascal  pad:\"'0'\"  strict:N")
            # card `thash-strkey`: a chained hash on the root keyed by the string;
            # card `thash-g-ixspec`: with an xref half the time (a third stream)
            if srnd.random() < 0.5:
                fields.append(("Root", f"ind_{r.lower()}_name", r, "Thash"))
                uq = "N" if srnd.random() < 1 / 3 else "Y"
                attrs.append(f"dmmeta.thash  field:Root.ind_{r.lower()}_name  hashfld:{r}.name  unique:{uq}")
                if xrnd.random() < 0.5:
                    xrefs.append(f"dmmeta.xref  field:Root.ind_{r.lower()}_name  inscond:true  via:\"\"")
        if srnd.random() < 0.3:
            fields.append((r, "code", "char", "Smallstr"))
            attrs.append(f"dmmeta.smallstr  field:{r}.code  length:{srnd.randint(1, 12)}"
                         "  strtype:rightpad  pad:\"' '\"  strict:N")
    # card `fbuf`: byte buffers on rows and the root, from a fourth stream
    # (before the tails, which must stay last)
    frnd = random.Random(seed * 15485863 + 5)
    for o in rows + ["Root"]:
        if frnd.random() < 0.3:
            name = frnd.choice(["in_buf", "out_buf"])
            ty = frnd.choice(["Bytebuf", "Linebuf"])
            fields.append((o, name, frnd.choice(["char", "u8"]), "Fbuf"))
            attrs.append(f"dmmeta.fbuf  field:{o}.{name}  max:{frnd.randint(1, 24)}  fbuftype:{ty}"
                         "  insready:\"\"  inseof:\"\"  iotype:nofd  comment:\"\"")
    # card `inlary-rest`: a counted inline array (min 0 < max), from a fifth stream
    irnd = random.Random(seed * 104729 + 5)
    if irnd.random() < 0.5:
        out.append('dmmeta.ctype  ctype:Slot  comment:"An element of a counted inline array"')
        fields.append(("Slot", "v", irnd.choice(["u64", "u32"]), "Val"))
        o = irnd.choice(rows + ["Root"])
        fields.append((o, "slot", "Slot", "Inlary"))
        attrs.append(f"dmmeta.inlary  field:{o}.slot  min:0  max:{irnd.randint(1, 8)}  comment:\"\"")

    # card `tier3-small`: a word with bitfields, and a Ptr under an xref (with a cascdel
    # half the time), from a seventh stream
    brnd = random.Random(seed * 104729 + 13)
    if brnd.random() < 0.6:
        o = brnd.choice(rows + ["Root"])
        t = brnd.choice(["u64", "u32", "u8"])
        bits = {"u64": 64, "u32": 32, "u8": 8}[t]
        fields.append((o, "word", t, "Val"))
        for k in range(brnd.randint(1, 3)):
            w = brnd.randint(1, bits)
            off = brnd.randint(0, bits - w)
            fields.append((o, f"bf{k}", brnd.choice(["u64", "u32", "u8", "bool"]), "Bitfld"))
            attrs.append(f"dmmeta.bitfld  field:{o}.bf{k}  offset:{off}  width:{w}  srcfield:{o}.word  comment:\"\"")
    for r in rows:
        if brnd.random() < 0.4:
            o = brnd.choice(["Root"] + [t for _, t in ups[r]])
            name = f"c1_{r.lower()}"
            fields.append((o, name, r, "Ptr"))
            via = '""' if o == "Root" else f"{r}.{next(f for f, t in ups[r] if t == o)}"
            xrefs.append(f"dmmeta.xref  field:{o}.{name}  inscond:true  via:{via}")
            if brnd.random() < 0.5:
                attrs.append(f"dmmeta.cascdel  field:{o}.{name}  comment:\"\"")

    # card `tier5-triage`: a one-word bit set, and a presence mask over a row's
    # fields (u64: a bit per field), from an eighth stream; before the tails
    # (a Varlen is last on its row)
    qrnd = random.Random(seed * 104729 + 17)
    if qrnd.random() < 0.5:
        o = qrnd.choice(rows + ["Root"])
        fields.append((o, "bset", qrnd.choice(["u64", "u32", "u8"]), "Val"))
        attrs.append(f"dmmeta.fbitset  field:{o}.bset  comment:\"\"")
    if qrnd.random() < 0.4:
        o = qrnd.choice(rows)
        fields.append((o, "pmask", "u64", "Val"))
        attrs.append(f"dmmeta.pmaskfld  field:{o}.pmask  filter_print:N  comment:\"\"")

    # card `varlen`: a byte tail, last on its row, from a third stream
    vrnd = random.Random(seed * 104729 + 3)
    for r in rows:
        if vrnd.random() < 0.4:
            fields.append((r, "tail", vrnd.choice(["char", "u8"]), "Varlen"))
            attrs.append(f"dmmeta.inlary  field:{r}.tail  min:0  max:{vrnd.randint(1, 24)}  comment:\"\"")

    # card `cascdel`: a cascading delete on some xref'd Llist or chained Thash, from a sixth stream
    crnd = random.Random(seed * 104729 + 7)
    rts = {f"{o}.{n}": rt for (o, n, a, rt) in fields}
    for x in list(xrefs):
        q = x.split("field:")[1].split()[0]
        opened = any(f"field:{q} " in a and "open:Y" in a for a in attrs)
        if rts.get(q) in ("Llist", "Thash") and not opened and crnd.random() < 0.4:
            attrs.append(f"dmmeta.cascdel  field:{q}  comment:\"\"")

    out.append("")
    for (o, n, a, rt) in fields:
        out.append(f'dmmeta.field  field:{o}.{n}  arg:{a}  reftype:{rt}  comment:""')
    out.append("")
    out.extend(attrs)
    out.append("")
    out.extend(xrefs)
    out.append("")
    out.append('amcc.root  ctype:Root  comment:""')
    print("\n".join(out))


if __name__ == "__main__":
    main()
