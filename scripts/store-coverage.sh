#!/usr/bin/env bash
# Check generic-store coverage for one or more .ssim schemas:
# compares pools (Tpool), indexes (Llist/Rbtree/Thash/Bheap/Atree/Ptrary),
# and Tarys declared in each .ssim file against what <Stem>View.lean and
# <Stem>Store.lean expose, and fails if anything is omitted without being
# listed with a non-empty reason in `storeExclusions`.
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

ssim_pools = []
ssim_ixs = []
ssim_tarys = []

with open(spec_path, "r", encoding="utf-8") as fh:
    for raw in fh:
        line = raw.strip()
        if not line.startswith("dmmeta.field"):
            continue
        kv = parse_ssim_tokens(line)
        fld = kv.get("field", "")
        rt = kv.get("reftype", "")
        if "." not in fld:
            continue
        owner, fname = fld.rsplit(".", 1)
        nm = f"{mangle(owner)}.{mangle(fname)}"
        if rt == "Tpool":
            ssim_pools.append(nm)
        elif rt in IX_REFTYPES:
            ssim_ixs.append(nm)
        elif rt == "Tary":
            ssim_tarys.append(nm)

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
excls = parse_exclusions(stxt)

if decl_pools is None or decl_ixs is None or decl_tarys is None or excls is None:
    errors.append("missing storeDeclared*/storeExclusions definitions in Store.lean")

if not re.search(r"theorem\s+store_coverage_complete\b.*?storeCoverageOk\s+view\s+storeCfg\s+storeDeclaredPools\s+storeDeclaredIxs\s+storeDeclaredTarys\s+storeExclusions\s*=\s*true\s*:=\s*by\s+decide", stxt, re.S):
    errors.append("missing kernel-checked `theorem store_coverage_complete` in Store.lean")

# Reconcile raw .ssim parse against generated storeDeclared* lists (exact multiset match)
if decl_pools is not None and sorted(decl_pools) != sorted(ssim_pools):
    errors.append(f"declared pools mismatch: ssim={sorted(ssim_pools)} vs Store.lean={sorted(decl_pools)}")
if decl_ixs is not None and sorted(decl_ixs) != sorted(ssim_ixs):
    errors.append(f"declared ixs mismatch: ssim={sorted(ssim_ixs)} vs Store.lean={sorted(decl_ixs)}")
if decl_tarys is not None and sorted(decl_tarys) != sorted(ssim_tarys):
    errors.append(f"declared tarys mismatch: ssim={sorted(ssim_tarys)} vs Store.lean={sorted(decl_tarys)}")

# Extract exposed names from <Stem>View.lean / <Stem>Store.lean
# Pool aliases: `/-- The pool `Owner.fld` ... -/\ndef p_... : Fin view.np := ⟨i, ...⟩`
exp_pools_all = []
for m in re.finditer(r"/--\s*The pool `([^`]+)`[^\n]*\n\s*def\s+p_\S+\s*:\s*Fin\s+view\.np\s*:=\s*⟨(\d+),", vtxt):
    owner, fname = m.group(1).rsplit(".", 1)
    exp_pools_all.append((int(m.group(2)), f"{mangle(owner)}.{mangle(fname)}"))

# Index aliases: `/-- The index `Owner.fld` ... -/\ndef i_... : Fin view.ni := ⟨k, ...⟩`
exp_ixs_all = []
for m in re.finditer(r"/--\s*The index `([^`]+)`[^\n]*\n\s*def\s+i_\S+\s*:\s*Fin\s+view\.ni\s*:=\s*⟨(\d+),", vtxt):
    owner, fname = m.group(1).rsplit(".", 1)
    exp_ixs_all.append((int(m.group(2)), f"{mangle(owner)}.{mangle(fname)}"))

# Tary aliases: `/-- The `Tary` `Owner.fld`. -/\ndef a_... : Fin view.tarys.length := ⟨ai, ...⟩`
exp_tarys_all = []
for m in re.finditer(r"/--\s*The `Tary` `([^`]+)`\.[^\n]*\n\s*def\s+a_\S+\s*:\s*Fin\s+view\.tarys\.length\s*:=\s*⟨(\d+),", stxt):
    owner, fname = m.group(1).rsplit(".", 1)
    exp_tarys_all.append((int(m.group(2)), f"{mangle(owner)}.{mangle(fname)}"))

# Check storeCfg.poolAllocOk / aryOk / ixMeta to filter out any disabled entries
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

excl_map = {}
if excls is not None:
    for cat, nm, why in excls:
        if not why.strip():
            errors.append(f"empty exclusion reason for [{cat}] {nm}")
        if (cat, nm) in excl_map:
            errors.append(f"duplicate exclusion for [{cat}] {nm}")
        excl_map[(cat, nm)] = why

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

print(
    f"store-coverage: {stem}  "
    f"declared {len(ssim_pools)}/{len(ssim_ixs)}/{len(ssim_tarys)} -> "
    f"exposed {len(exp_pools)}/{len(exp_ixs)}/{len(exp_tarys)}"
    + (f"  (exclusions: {len(excls or [])})" if (excls or []) else "")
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
