#!/usr/bin/env bash
# Check generic-store coverage for one or more .ssim schemas:
# compares pools (Tpool), indexes (Llist/Rbtree/Thash/Bheap/Atree/Ptrary),
# Tarys, and non-container fields declared in each .ssim file against what
# <Stem>View.lean and <Stem>Store.lean expose, and fails if anything is
# omitted without being listed with a non-empty reason in `storeExclusions`.
#
#   scripts/store-coverage.sh <file.ssim>...
#   scripts/store-coverage.sh --gen-dir <dir> <file.ssim>
set -euo pipefail
cd "$(dirname "$0")/.."

gen_dir=""
if [ "${1:-}" = "--gen-dir" ]; then
  gen_dir="${2:?missing directory after --gen-dir}"
  shift 2
fi

if [ $# -eq 0 ]; then
  echo "usage: $0 [--gen-dir <dir>] <file.ssim>..." >&2
  exit 2
fi

if [ -z "$gen_dir" ] && [ ! -x .lake/build/bin/amcc ]; then
  lake build amcc >/dev/null
fi

tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

status=0
for spec in "$@"; do
  stem="$(basename "$spec" .ssim)"
  mod="$(echo "${stem:0:1}" | tr a-z A-Z)${stem:1}"
  if [ -n "$gen_dir" ]; then
    dir="$gen_dir"
  else
    dir="$tmp/s_$stem"
    if ! .lake/build/bin/amcc --ssim "$spec" --out "$dir" >/dev/null 2>"$tmp/err"; then
      err="$(grep -v '^$' "$tmp/err" | grep -v -i 'deprecated\|note:\|warning' | tail -1)"
      echo "store-coverage: $stem FAIL — amcc rejected schema: $err" >&2
      status=1
      continue
    fi
  fi
  if ! python3 -I - "$spec" "$dir/${mod}View.lean" "$dir/${mod}Store.lean" "$stem" <<'PY'
import re, sys

spec_path, view_path, store_path, stem = sys.argv[1:5]

def mangle(s: str) -> str:
    # Mirrors Dmmeta.mangle (strptr_PrintCppIdent): '.', ':', '-', '/' -> '_'
    return re.sub(r'[^A-Za-z0-9_]', '_', s)

def parse_ssim_tokens(line: str) -> dict:
    # Parse ssim key:value pairs (handling quoted values)
    out = {}
    i = 0
    n = len(line)
    # skip record tag
    while i < n and not line[i].isspace():
        i += 1
    while i < n:
        while i < n and line[i].isspace():
            i += 1
        if i >= n:
            break
        ks = i
        while i < n and line[i] != ':' and not line[i].isspace():
            i += 1
        if i >= n or line[i] != ':':
            break
        key = line[ks:i]
        i += 1
        if i < n and line[i] in ('"', "'"):
            q = line[i]
            i += 1
            buf = []
            while i < n and line[i] != q:
                if line[i] == '\\' and i + 1 < n:
                    i += 1
                buf.append(line[i])
                i += 1
            if i < n and line[i] == q:
                i += 1
            val = ''.join(buf)
        else:
            vs = i
            while i < n and not line[i].isspace():
                i += 1
            val = line[vs:i]
        out[key] = val
    return out

IX_REFTYPES = {"Llist", "Rbtree", "Thash", "Bheap", "Atree", "Ptrary"}

ssim_root = None
ssim_substrs = set()
ssim_pools = []
ssim_ixs = []
ssim_tarys = []
ssim_fields = []
field_arg = {}  # "Ctype.fld" -> mangled arg
field_rt = {}   # "Ctype.fld" -> reftype

with open(spec_path, "r", encoding="utf-8") as fh:
    raw_lines = [raw.strip() for raw in fh]

# First pass: collect root and virtual `dmmeta.substr` fields (dropped by Ssim.readDb)
for line in raw_lines:
    if line.startswith("amcc.root "):
        kv = parse_ssim_tokens(line)
        if "ctype" in kv:
            ssim_root = mangle(kv["ctype"])
    elif line.startswith("dmmeta.substr "):
        kv = parse_ssim_tokens(line)
        fld = kv.get("field", "")
        if "." in fld:
            owner, fname = fld.rsplit(".", 1)
            ssim_substrs.add(f"{mangle(owner)}.{mangle(fname)}")

for line in raw_lines:
    if not line.startswith("dmmeta.field"):
        continue
    kv = parse_ssim_tokens(line)
    fld = kv.get("field", "")
    rt = kv.get("reftype", "")
    arg = kv.get("arg", "")
    if "." not in fld:
        continue
    owner, fname = fld.rsplit(".", 1)
    nm = f"{mangle(owner)}.{mangle(fname)}"
    if nm in ssim_substrs:
        continue
    field_arg[nm] = mangle(arg)
    field_rt[nm] = rt
    if rt == "Tpool":
        ssim_pools.append(nm)
    elif rt in IX_REFTYPES:
        ssim_ixs.append(nm)
    elif rt == "Tary":
        ssim_tarys.append(nm)
    else:
        ssim_fields.append(nm)

with open(view_path, "r", encoding="utf-8") as fh:
    vtxt = fh.read()
with open(store_path, "r", encoding="utf-8") as fh:
    stxt = fh.read()

def parse_str_list(txt: str, def_name: str):
    m = re.search(rf"def\s+{re.escape(def_name)}\s*:\s*List\s+String\s*:=\s*\[(.*?)\]", txt, re.S)
    if not m:
        return None
    return re.findall(r'"((?:[^"\\]|\\.)*)"', m.group(1))

def parse_exclusions(txt: str):
    m = re.search(r"def\s+storeExclusions\s*:\s*List\s+\(String\s*×\s*String\s*×\s*String\)\s*:=\s*\[(.*?)\]", txt, re.S)
    if not m:
        return None
    return re.findall(r'\(\s*"((?:[^"\\]|\\.)*)"\s*,\s*"((?:[^"\\]|\\.)*)"\s*,\s*"((?:[^"\\]|\\.)*)"\s*\)', m.group(1))

errors = []

decl_pools = parse_str_list(stxt, "storeDeclaredPools")
decl_ixs = parse_str_list(stxt, "storeDeclaredIxs")
decl_tarys = parse_str_list(stxt, "storeDeclaredTarys")
decl_fields = parse_str_list(stxt, "storeDeclaredFields")
excls = parse_exclusions(stxt)

if decl_pools is None or decl_ixs is None or decl_tarys is None or decl_fields is None or excls is None:
    errors.append("missing storeDeclared*/storeExclusions definitions in Store.lean")

if not re.search(r"theorem\s+store_coverage_complete\b.*?storeCoverageOk\s+view\s+storeCfg\s+storeDeclaredPools\s+storeDeclaredIxs\s+storeDeclaredTarys\s+storeDeclaredFields\s+storeExclusions\s*=\s*true\s*:=\s*by\s+decide", stxt, re.S):
    errors.append("missing kernel-checked `theorem store_coverage_complete` in Store.lean")

# Reconcile raw .ssim parse against generated storeDeclared* lists (exact multiset match)
if decl_pools is not None and sorted(decl_pools) != sorted(ssim_pools):
    errors.append(f"declared pools mismatch: ssim={sorted(ssim_pools)} vs Store.lean={sorted(decl_pools)}")
if decl_ixs is not None and sorted(decl_ixs) != sorted(ssim_ixs):
    errors.append(f"declared ixs mismatch: ssim={sorted(ssim_ixs)} vs Store.lean={sorted(decl_ixs)}")
if decl_tarys is not None and sorted(decl_tarys) != sorted(ssim_tarys):
    errors.append(f"declared tarys mismatch: ssim={sorted(ssim_tarys)} vs Store.lean={sorted(decl_tarys)}")
if decl_fields is not None and sorted(decl_fields) != sorted(ssim_fields):
    errors.append(f"declared fields mismatch: ssim={sorted(ssim_fields)} vs Store.lean={sorted(decl_fields)}")

# Extract exposed containers from <Stem>View.lean / <Stem>Store.lean
exp_pools_all = []
pool_elem_by_idx = {}
for m in re.finditer(r"/--\s*The pool `([^`]+)`\s*\(`([^`]+)` rows\)\.[^\n]*\n\s*def\s+p_\S+\s*:\s*Fin\s+view\.np\s*:=\s*⟨(\d+),", vtxt):
    owner, fname = m.group(1).rsplit(".", 1)
    idx = int(m.group(3))
    exp_pools_all.append((idx, f"{mangle(owner)}.{mangle(fname)}"))
    pool_elem_by_idx[idx] = m.group(2)

exp_ixs_all = []
for m in re.finditer(r"/--\s*The index `([^`]+)`[^\n]*\n\s*def\s+i_\S+\s*:\s*Fin\s+view\.ni\s*:=\s*⟨(\d+),", vtxt):
    owner, fname = m.group(1).rsplit(".", 1)
    exp_ixs_all.append((int(m.group(2)), f"{mangle(owner)}.{mangle(fname)}"))

exp_tarys_all = []
tary_elem_by_idx = {}
for m in re.finditer(r"/--\s*The `Tary` `([^`]+)`\.[^\n]*\n\s*def\s+a_\S+\s*:\s*Fin\s+view\.tarys\.length\s*:=\s*⟨(\d+),", stxt):
    owner, fname = m.group(1).rsplit(".", 1)
    idx = int(m.group(2))
    nm = f"{mangle(owner)}.{mangle(fname)}"
    exp_tarys_all.append((idx, nm))
    if nm in field_arg:
        tary_elem_by_idx[idx] = field_arg[nm]

m_pa = re.search(r"poolAllocOk\s*:=\s*([^\n]+)", stxt)
m_ao = re.search(r"aryOk\s*:=\s*([^\n]+)", stxt)
m_im = re.search(r"ixMeta\s*:=\s*([^\n]+)", stxt)

def parse_fin_bool(expr: str, idx: int) -> bool:
    expr = expr.strip()
    if expr == "fun _ => true":
        return True
    if expr == "fun _ => false":
        return False
    m = re.search(rf"\|\s*{idx}\s*=>\s*(true|false)", expr)
    if m:
        return m.group(1) == "true"
    return False

def parse_fin_some(expr: str, idx: int) -> bool:
    expr = expr.strip()
    if expr == "fun _ => none":
        return False
    m = re.search(rf"\|\s*{idx}\s*=>\s*(some\b|none\b)", expr)
    if m:
        return m.group(1) == "some"
    return False

exp_pools = [nm for idx, nm in exp_pools_all if m_pa and parse_fin_bool(m_pa.group(1), idx)]
exp_ixs = [nm for idx, nm in exp_ixs_all if m_im and parse_fin_some(m_im.group(1), idx)]
exp_tarys = [nm for idx, nm in exp_tarys_all if m_ao and parse_fin_bool(m_ao.group(1), idx)]

# Resolve a sub-object chain starting from ctype `base` via ssim `field_arg`
def walk_chain(base: str, steps: list[str]):
    cur = base
    for s in steps:
        nxt = field_arg.get(f"{cur}.{s}")
        if not nxt:
            return None
        cur = nxt
    return cur

# Independently parse exposed fields from storeCfg (`fields`, `strFields`, `aryFields`)
# and structural sub-object container fields from `view` (`rootInls`, `rootSubs`, `inls`, `subs`)
def extract_cfg_block(txt: str, key: str) -> str:
    m2 = re.search(rf"\b{key}\s*:=\s*\[\s*\]", txt)
    if m2:
        return ""
    m = re.search(rf"\b{key}\s*:=\s*\[(.*?)\n  \]", txt, re.S)
    if m:
        return m.group(1)
    return ""

exp_scalar_fields = set()
exp_ptr_fields = set()
exp_subobj_fields = set()
exp_str_fields = set()
exp_tary_fields = set()
exp_struct_fields = set()

fields_blk = extract_cfg_block(stxt, "fields")
for line in fields_blk.splitlines():
    line = line.strip().rstrip(",")
    if not line.startswith("("):
        continue
    # Parse `(tgt, "fld", .scalar ... | .upptr ...)`
    m = re.match(r'^\((.+),\s*"([^"]+)",\s*(\.scalar\b.*|\.upptr\b.*)\)$', line)
    if not m:
        errors.append(f"could not parse storeCfg.fields entry: {line}")
        continue
    tgt, fn, fty = m.group(1).strip(), m.group(2), m.group(3).strip()
    is_ptr = fty.startswith(".upptr")
    is_sub = False
    cn = None
    if tgt == ".root":
        cn = ssim_root
    elif tgt.startswith(".rootInl "):
        is_sub = True
        mt = re.match(r'^\.rootInl\s+"([^"]+)"\s+\d+$', tgt)
        if mt and ssim_root:
            cn = walk_chain(ssim_root, [mt.group(1)])
    elif tgt.startswith(".rootSub "):
        is_sub = True
        mt = re.match(r'^\.rootSub\s+"([^"]+)"\s+\[(.*)\]$', tgt)
        if mt and ssim_root:
            rest = re.findall(r'"([^"]+)"', mt.group(2))
            cn = walk_chain(ssim_root, [mt.group(1)] + rest)
    elif tgt.startswith(".rows "):
        mt = re.match(r'^\.rows\s+⟨(\d+),', tgt)
        if mt:
            cn = pool_elem_by_idx.get(int(mt.group(1)))
    elif tgt.startswith(".inl "):
        is_sub = True
        mt = re.match(r'^\.inl\s+⟨(\d+),[^⟩]*⟩\s+"([^"]+)"\s+\d+$', tgt)
        if mt:
            base = pool_elem_by_idx.get(int(mt.group(1)))
            if base:
                cn = walk_chain(base, [mt.group(2)])
    elif tgt.startswith(".sub "):
        is_sub = True
        mt = re.match(r'^\.sub\s+⟨(\d+),[^⟩]*⟩\s+"([^"]+)"\s+\[(.*)\]$', tgt)
        if mt:
            base = pool_elem_by_idx.get(int(mt.group(1)))
            rest = re.findall(r'"([^"]+)"', mt.group(3))
            if base:
                cn = walk_chain(base, [mt.group(2)] + rest)
    if not cn:
        errors.append(f"could not resolve target ctype for storeCfg.fields entry: {line}")
        continue
    nm = f"{cn}.{fn}"
    if is_sub:
        exp_subobj_fields.add(nm)
    if is_ptr:
        exp_ptr_fields.add(nm)
    else:
        exp_scalar_fields.add(nm)

str_blk = extract_cfg_block(stxt, "strFields")
for line in str_blk.splitlines():
    line = line.strip().rstrip(",")
    if not line.startswith("("):
        continue
    m = re.match(r'^\(⟨(\d+),[^⟩]*⟩,\s*"([^"]+)",\s*\d+\)$', line)
    if not m:
        errors.append(f"could not parse storeCfg.strFields entry: {line}")
        continue
    cn = pool_elem_by_idx.get(int(m.group(1)))
    if cn:
        exp_str_fields.add(f"{cn}.{m.group(2)}")

ary_blk = extract_cfg_block(stxt, "aryFields")
for line in ary_blk.splitlines():
    line = line.strip().rstrip(",")
    if not line.startswith("("):
        continue
    m = re.match(r'^\(⟨(\d+),[^⟩]*⟩,\s*"([^"]+)",', line)
    if not m:
        errors.append(f"could not parse storeCfg.aryFields entry: {line}")
        continue
    ai = int(m.group(1))
    if m_ao and parse_fin_bool(m_ao.group(1), ai):
        cn = tary_elem_by_idx.get(ai)
        if cn:
            exp_tary_fields.add(f"{cn}.{m.group(2)}")

# Structural sub-object fields declared in `view` (`rootInls`, `rootSubs`, `inls`, `subs`)
m_ri = re.search(r"^\s*rootInls\s*:=\s*(.+)$", vtxt, re.M)
if m_ri and ssim_root:
    for a in re.findall(r'\("([^"]+)",\s*\d+\)', m_ri.group(1)):
        exp_struct_fields.add(f"{ssim_root}.{a}")

m_rs = re.search(r"^\s*rootSubs\s*:=\s*(.+)$", vtxt, re.M)
if m_rs and ssim_root:
    for grp in re.findall(r'\[([^\[\]]+)\]', m_rs.group(1)):
        path = re.findall(r'"([^"]+)"', grp)
        if len(path) == 1:
            exp_struct_fields.add(f"{ssim_root}.{path[0]}")
        elif len(path) >= 2:
            par = walk_chain(ssim_root, path[:-1])
            if par:
                exp_struct_fields.add(f"{par}.{path[-1]}")

m_inls = re.search(r"^\s*inls\s*:=\s*(.+)$", vtxt, re.M)
if m_inls:
    for m_arm in re.finditer(r'\|\s*(\d+)\s*=>\s*\[([^\]]*)\]', m_inls.group(1)):
        base = pool_elem_by_idx.get(int(m_arm.group(1)))
        if base:
            for a in re.findall(r'\("([^"]+)",\s*\d+\)', m_arm.group(2)):
                exp_struct_fields.add(f"{base}.{a}")

m_subs = re.search(r"^\s*subs\s*:=\s*(.+)$", vtxt, re.M)
if m_subs:
    arms = re.split(r'\|\s*(?=\d+\s*=>|_\s*=>)', m_subs.group(1))
    for arm in arms:
        ma = re.match(r'^(\d+)\s*=>\s*(.+)$', arm.strip())
        if not ma:
            continue
        base = pool_elem_by_idx.get(int(ma.group(1)))
        if not base:
            continue
        for grp in re.findall(r'\[([^\[\]]+)\]', ma.group(2)):
            path = re.findall(r'"([^"]+)"', grp)
            if len(path) == 1:
                exp_struct_fields.add(f"{base}.{path[0]}")
            elif len(path) >= 2:
                par = walk_chain(base, path[:-1])
                if par:
                    exp_struct_fields.add(f"{par}.{path[-1]}")

exp_fields = exp_scalar_fields | exp_ptr_fields | exp_str_fields | exp_tary_fields | exp_struct_fields

excl_map = {}
excl_ctypes = set()
if excls is not None:
    for cat, nm, why in excls:
        if not why.strip():
            errors.append(f"empty exclusion reason for [{cat}] {nm}")
        if (cat, nm) in excl_map:
            errors.append(f"duplicate exclusion for [{cat}] {nm}")
        excl_map[(cat, nm)] = why
        if cat == "ctype":
            excl_ctypes.add(nm)

for cat, decl, exp in [
    ("pool", ssim_pools, exp_pools),
    ("ix", ssim_ixs, exp_ixs),
    ("tary", ssim_tarys, exp_tarys),
]:
    exp_set = set(exp)
    decl_set = set(decl)
    for nm in decl:
        if nm not in exp_set and (cat, nm) not in excl_map:
            errors.append(f"silently omitted [{cat}] {nm} (neither exposed nor in storeExclusions)")
    for (ecat, enm) in excl_map:
        if ecat == cat:
            if enm not in decl_set:
                errors.append(f"exclusion [{cat}] {enm} is not declared in {spec_path}")
            if enm in exp_set:
                errors.append(f"exclusion [{cat}] {enm} is already exposed")

decl_fields_set = set(ssim_fields)
for nm in ssim_fields:
    owner = nm.split(".", 1)[0]
    if nm not in exp_fields and ("field", nm) not in excl_map and owner not in excl_ctypes:
        errors.append(f"silently omitted [field] {nm} (neither exposed nor excluded by field/ctype)")
for (ecat, enm) in excl_map:
    if ecat == "field":
        owner = enm.split(".", 1)[0]
        if enm not in decl_fields_set:
            errors.append(f"exclusion [field] {enm} is not declared in {spec_path}")
        if enm in exp_fields:
            errors.append(f"exclusion [field] {enm} is already exposed")
        if owner in excl_ctypes:
            errors.append(f"double exclusion: [field] {enm} is already covered by [ctype] {owner}")
    elif ecat == "ctype":
        c_flds = [nm for nm in ssim_fields if nm.split(".", 1)[0] == enm]
        if not c_flds:
            errors.append(f"exclusion [ctype] {enm} has no declared non-container fields in {spec_path}")
        if any(nm in exp_fields for nm in c_flds):
            errors.append(f"exclusion [ctype] {enm} has exposed fields")
    elif ecat not in ("pool", "ix", "tary"):
        errors.append(f"unknown exclusion category [{ecat}] {enm}")

# Breakdown of exposed declared fields by kind (disjoint partition of exp_fields ∩ decl_fields_set)
exp_decl = [nm for nm in ssim_fields if nm in exp_fields]
n_sub_val = sum(1 for nm in exp_decl if nm in exp_subobj_fields)
n_top_scalar = sum(1 for nm in exp_decl if nm in exp_scalar_fields and nm not in exp_subobj_fields)
n_top_ptr = sum(1 for nm in exp_decl if nm in exp_ptr_fields and nm not in exp_subobj_fields)
n_str = sum(1 for nm in exp_decl if nm in exp_str_fields)
n_tary_only = sum(1 for nm in exp_decl if nm in exp_tary_fields and nm not in exp_scalar_fields and nm not in exp_ptr_fields)
n_struct = sum(1 for nm in exp_decl if nm in exp_struct_fields)
n_excl_fields = len(ssim_fields) - len(exp_decl)

print(
    f"store-coverage: {stem}  "
    f"containers {len(ssim_pools)}/{len(ssim_ixs)}/{len(ssim_tarys)} -> "
    f"{len(exp_pools)}/{len(exp_ixs)}/{len(exp_tarys)}  "
    f"fields {len(ssim_fields)} -> {len(exp_decl)} "
    f"(top-scalar={n_top_scalar}, top-ptr={n_top_ptr}, subobj={n_sub_val}, "
    f"str={n_str}, tary-leaf={n_tary_only}, struct={n_struct}; excl={n_excl_fields})"
    + (f"  [excl entries: {len(excls or [])}]" if (excls or []) else "")
)
for cat, nm, why in (excls or []):
    print(f"  excl [{cat}] {nm}: {why}")

if errors:
    for e in errors:
        print(f"store-coverage: {stem} FAIL — {e}", file=sys.stderr)
    sys.exit(1)
PY
  then
    status=1
  fi
done
exit "$status"
