#!/usr/bin/env bash
# Reproduce the side-by-side AMCC (C) vs OpenACR amc (C++) benchmark table
# from a clean clone, given the path of an OpenACR checkout.
#
#   scripts/bench-compare.sh <openacr-dir> [sizes...]
#   HOST=server scripts/bench-compare.sh <remote-openacr-dir> [sizes...]
#
# Defaults:
#   sizes      = 1000 10000 100000 1000000
#   REPS       = 5
#   OPT_FLAGS  = "-O3 -msse4.2"
#   GPROF      = 1     (flat profile at largest size for both AMCC and amc)
#   CHECK_IDLE = 0     (set to 1 to refuse timing when 1-min load >= 1.0)
#   OUT_DIR    = ""    (optional directory to save raw.txt, table.md, profiles)
#
# Never modifies <openacr-dir>: works in a fresh scratch copy.
set -euo pipefail
cd "$(dirname "$0")/.."

if [ $# -lt 1 ]; then
  echo "Usage: [HOST=server] $0 <openacr-dir> [sizes...]" >&2
  exit 1
fi

OPENACR_SRC="$1"
shift
sizes=("$@")
[ ${#sizes[@]} -eq 0 ] && sizes=(1000 10000 100000 1000000)

REPS="${REPS:-5}"
OPT_FLAGS="${OPT_FLAGS:--O3 -msse4.2}"
GPROF="${GPROF:-1}"
CHECK_IDLE="${CHECK_IDLE:-0}"
OUT_DIR="${OUT_DIR:-}"

lake build amcc >/dev/null
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

lake exe amcc --ssim scripts/ssim/round1.ssim --out "$tmp/gen" >/dev/null 2>&1
mkdir -p "$tmp/bundle/amcc" "$tmp/bundle/amc"
cp "$tmp/gen/round1_gen.c" "$tmp/gen/round1_gen.h" \
   runtime/amcc_alloc.h runtime/valloc.h runtime/amcc_region.c \
   bench/round1_bench.c "$tmp/bundle/amcc/"
cp bench/amc/amcc_bench.ssim bench/amc/amcc_bench.h bench/amc/amcc_bench.cpp \
   "$tmp/bundle/amc/"

cat > "$tmp/bundle/run.sh" <<'EOF'
#!/usr/bin/env bash
set -euo pipefail
WORK="$(cd "$(dirname "$0")" && pwd)"
OPENACR_SRC="$1"
shift

CC="${CC:-gcc}"
CXX="${CXX:-g++}"
OPT_FLAGS="${OPT_FLAGS:--O3 -msse4.2}"
REPS="${REPS:-5}"
GPROF="${GPROF:-1}"
CHECK_IDLE="${CHECK_IDLE:-0}"

UPTIME_START="$(uptime)"
if [ "$CHECK_IDLE" = 1 ]; then
  load1="$(awk '{print $1}' /proc/loadavg 2>/dev/null || echo "$UPTIME_START" | sed 's/.*load average[s]*: *\([0-9.]*\).*/\1/')"
  if awk -v l="$load1" 'BEGIN { exit !(l >= 1.0) }'; then
    echo "bench-compare: refusing to time while host is busy (1-min load $load1 >= 1.0)" >&2
    exit 2
  fi
fi

# 1. Copy OpenACR checkout to scratch directory and generate amcc_bench via amc
if [ ! -d "$OPENACR_SRC" ]; then
  echo "bench-compare: OpenACR directory not found: $OPENACR_SRC" >&2
  exit 1
fi
cp -a "$OPENACR_SRC" "$WORK/openacr"
cd "$WORK/openacr"
bin/acr -insert -write < "$WORK/amc/amcc_bench.ssim" >/dev/null
mkdir -p cpp/amcc_bench
cp "$WORK/amc/amcc_bench.h" include/amcc_bench.h
cp "$WORK/amc/amcc_bench.cpp" cpp/amcc_bench/amcc_bench.cpp
bin/amc >/dev/null

# 2. Build amc side: (a) as abt builds release; (b) direct g++ with OPT_FLAGS
bin/abt amcc_bench -cfg release -build >/dev/null
cp build/release/amcc_bench "$WORK/bin_amc_abt"
ABT_CMD="$(bin/abt amcc_bench -cfg release -printcmd -force | grep 'cpp/gen/amcc_bench_gen.cpp' | head -1)"

"$CXX" $OPT_FLAGS -DAOS_SSE42 -iquote . \
  -o "$WORK/bin_amc_match" \
  cpp/gen/amcc_bench_gen.cpp cpp/amcc_bench/amcc_bench.cpp \
  -Wl,--gc-sections \
  build/release/algo_lib-x86_64.a build/release/lib_json-x86_64.a build/release/algo_lib-x86_64.a \
  -pthread -ldl -lm

# 3. Build AMCC side three ways: (i) sep TUs, (ii) -flto, (iii) single TU
cd "$WORK/amcc"
"$CC" -std=c17 $OPT_FLAGS -Wall -Wextra -Werror -DNO_BARE -I. \
  -o "$WORK/bin_amcc_sep" round1_gen.c round1_bench.c amcc_region.c
"$CC" -std=c17 $OPT_FLAGS -flto -Wall -Wextra -Werror -DNO_BARE -I. \
  -o "$WORK/bin_amcc_lto" round1_gen.c round1_bench.c amcc_region.c
"$CC" -std=c17 $OPT_FLAGS -DAMCC_SINGLE_TU -Wall -Wextra -Werror -DNO_BARE -I. \
  -o "$WORK/bin_amcc_single" round1_bench.c amcc_region.c

# Record metadata
{
  echo "cpu: $(lscpu 2>/dev/null | sed -n 's/^Model name: *//p' | head -1 || uname -m)"
  echo "gcc: $("$CC" --version | head -1)"
  echo "g++: $("$CXX" --version | head -1)"
  echo "opt_flags: $OPT_FLAGS"
  echo "abt_cmd: $ABT_CMD"
  echo "openacr_commit: $(git -C "$OPENACR_SRC" rev-parse --short HEAD 2>/dev/null || echo unknown)"
  echo "uptime_start: $UPTIME_START"
  echo "uptime_before_timing: $(uptime)"
} > "$WORK/meta.txt"

# 4. Run benchmarks (REPS interleaved repetitions per size, pinned to one core)
PIN=""
command -v taskset >/dev/null 2>&1 && PIN="taskset -c 2"
: > "$WORK/raw.txt"
: > "$WORK/sizes.txt"

for r in $(seq "$REPS"); do
  for n in "$@"; do
    for v in amc_abt amc_match amcc_sep amcc_lto amcc_single; do
      if [ "$r" = 1 ] && [ "$n" = "$1" ]; then
        $PIN "$WORK/bin_$v" "$n" 2>>"$WORK/sizes.txt" | awk -v v="$v" '{ print v, $1, $2, $3 }' >> "$WORK/raw.txt"
      else
        $PIN "$WORK/bin_$v" "$n" 2>/dev/null | awk -v v="$v" '{ print v, $1, $2, $3 }' >> "$WORK/raw.txt"
      fi
    done
  done
done

echo "uptime_after: $(uptime)" >> "$WORK/meta.txt"
sort -u "$WORK/sizes.txt" >> "$WORK/meta.txt"

# 5. Optional gprof flat profiles at largest size
if [ "$GPROF" = 1 ]; then
  last=""
  for n in "$@"; do last="$n"; done

  cd "$WORK/amcc"
  "$CC" -std=c17 $OPT_FLAGS -g -pg -fno-inline-functions-called-once -DNO_BARE -I. \
    -o "$WORK/bin_amcc_sep_pg" round1_gen.c round1_bench.c amcc_region.c
  rm -f gmon.out
  $PIN "$WORK/bin_amcc_sep_pg" "$last" >/dev/null 2>&1
  gprof -b -p "$WORK/bin_amcc_sep_pg" gmon.out | head -35 > "$WORK/gprof_amcc_sep.txt"

  "$CC" -std=c17 $OPT_FLAGS -g -DAMCC_SINGLE_TU -pg -fno-inline-functions-called-once -DNO_BARE -I. \
    -o "$WORK/bin_amcc_single_pg" round1_bench.c amcc_region.c
  rm -f gmon.out
  $PIN "$WORK/bin_amcc_single_pg" "$last" >/dev/null 2>&1
  gprof -b -p "$WORK/bin_amcc_single_pg" gmon.out | head -35 > "$WORK/gprof_amcc_single.txt"

  cd "$WORK/openacr"
  "$CXX" $OPT_FLAGS -DAOS_SSE42 -g -pg -fno-inline-functions-called-once -iquote . \
    -o "$WORK/bin_amc_pg" \
    cpp/gen/amcc_bench_gen.cpp cpp/amcc_bench/amcc_bench.cpp \
    -Wl,--gc-sections \
    build/release/algo_lib-x86_64.a build/release/lib_json-x86_64.a build/release/algo_lib-x86_64.a \
    -pthread -ldl -lm
  rm -f gmon.out
  $PIN "$WORK/bin_amc_pg" "$last" >/dev/null 2>&1
  gprof -b -p "$WORK/bin_amc_pg" gmon.out | head -35 > "$WORK/gprof_amc.txt"
fi
EOF
chmod +x "$tmp/bundle/run.sh"

if [ -n "${HOST:-}" ]; then
  rd="$(ssh "$HOST" mktemp -d /tmp/amcc-bench-compare.XXXXXX)"
  trap 'ssh "$HOST" "rm -rf $rd" >/dev/null 2>&1 || true; rm -rf "$tmp"' EXIT
  scp -rq "$tmp/bundle/"* "$HOST:$rd/"
  ssh "$HOST" "OPT_FLAGS='$OPT_FLAGS' REPS='$REPS' GPROF='$GPROF' CHECK_IDLE='$CHECK_IDLE' bash '$rd/run.sh' '$OPENACR_SRC' ${sizes[*]}"
  scp -q "$HOST:$rd/raw.txt" "$HOST:$rd/meta.txt" "$tmp/"
  if [ "$GPROF" = 1 ]; then
    scp -q "$HOST:$rd/gprof_amcc_sep.txt" "$HOST:$rd/gprof_amcc_single.txt" "$HOST:$rd/gprof_amc.txt" "$tmp/"
  fi
else
  OPT_FLAGS="$OPT_FLAGS" REPS="$REPS" GPROF="$GPROF" CHECK_IDLE="$CHECK_IDLE" \
    bash "$tmp/bundle/run.sh" "$OPENACR_SRC" "${sizes[@]}"
  cp "$tmp/bundle/raw.txt" "$tmp/bundle/meta.txt" "$tmp/"
  if [ "$GPROF" = 1 ]; then
    cp "$tmp/bundle/gprof_amcc_sep.txt" "$tmp/bundle/gprof_amcc_single.txt" "$tmp/bundle/gprof_amc.txt" "$tmp/"
  fi
fi

python3 - "$tmp/raw.txt" "$tmp/meta.txt" "${sizes[@]}" > "$tmp/table.md" <<'PY'
import sys, statistics
from collections import defaultdict

raw_path, meta_path = sys.argv[1], sys.argv[2]
sizes = [int(x) for x in sys.argv[3:]]

data = defaultdict(list)
with open(raw_path) as f:
    for line in f:
        parts = line.split()
        if len(parts) == 4:
            v, op, n, val = parts[0], parts[1], int(parts[2]), float(parts[3])
            data[(v, op, n)].append(val)

med = {k: statistics.median(vs) for k, vs in data.items()}

# (op_key, amc_key, display_label)
OPS = [
    ("tpool_Alloc_new",   "tpool_Alloc_new",   "Tpool Alloc (new row)"),
    ("tpool_Alloc_free",  "tpool_Alloc_free",  "Tpool Alloc (free list)"),
    ("tpool_Delete",      "tpool_Delete",      "Tpool Delete"),
    ("llist_Insert",      "llist_Insert",      "Llist Insert"),
    ("llist_Remove",      "llist_Remove",      "Llist Remove"),
    ("llist_Iter",        "llist_Iter",        "Llist Iter (First/Next)"),
    ("tree_Insert",       "tree_Insert",       "Tree Insert (Rbtree vs Atree)"),
    ("tree_Remove",       "tree_Remove",       "Tree Remove (Rbtree vs Atree)"),
    ("tree_Find",         "tree_Find",         "Tree Find (Rbtree vs Atree)"),
    ("tree_First",        "tree_First",        "Tree First (Rbtree vs Atree)"),
    ("tree_Iter",         "tree_Iter",         "Tree Iter (Rbtree vs Atree)"),
    ("thash_InsertMaybe", "thash_InsertMaybe", "Thash InsertMaybe (chained)"),
    ("thash_Find_hit",    "thash_Find_hit",    "Thash Find hit (chained)"),
    ("thash_Find_miss",   "thash_Find_miss",   "Thash Find miss (chained)"),
    ("thash_Remove",      "thash_Remove",      "Thash Remove (chained)"),
    ("ohash_InsertMaybe", "thash_InsertMaybe", "Ohash InsertMaybe (vs amc Thash)"),
    ("ohash_Find_hit",    "thash_Find_hit",    "Ohash Find hit (vs amc Thash)"),
    ("ohash_Find_miss",   "thash_Find_miss",   "Ohash Find miss (vs amc Thash)"),
    ("ohash_Remove",           "thash_Remove",           "Ohash Remove (vs amc Thash)"),
    ("thash_rand_InsertMaybe", "thash_rand_InsertMaybe", "Thash InsertMaybe (rand)"),
    ("thash_rand_Find_hit",    "thash_rand_Find_hit",    "Thash Find hit (rand)"),
    ("thash_rand_Find_miss",   "thash_rand_Find_miss",   "Thash Find miss (rand)"),
    ("thash_rand_Remove",      "thash_rand_Remove",      "Thash Remove (rand)"),
    ("ohash_rand_InsertMaybe", "thash_rand_InsertMaybe", "Ohash InsertMaybe (rand, vs amc Thash)"),
    ("ohash_rand_Find_hit",    "thash_rand_Find_hit",    "Ohash Find hit (rand, vs amc Thash)"),
    ("ohash_rand_Find_miss",   "thash_rand_Find_miss",   "Ohash Find miss (rand, vs amc Thash)"),
    ("ohash_rand_Remove",      "thash_rand_Remove",      "Ohash Remove (rand, vs amc Thash)"),
    ("bheap_Insert",      "bheap_Insert",      "Bheap Insert"),
    ("bheap_RemoveFirst", "bheap_RemoveFirst", "Bheap RemoveFirst"),
    ("bheap_Remove",      "bheap_Remove",      "Bheap Remove (arbitrary)"),
    ("tary_Reserve",      "tary_Reserve",      "Tary Reserve (grow, ns/elem)"),
    ("tary_Alloc",        "tary_Alloc",        "Tary Alloc (append)"),
    ("tary_RemoveLast",   "tary_RemoveLast",   "Tary RemoveLast"),
    ("tary_qFind",        "tary_qFind",        "Tary qFind (unchecked read)"),
    ("tary_Find",         "tary_Find",         "Tary Find (checked read)"),
    ("xref_XrefMaybe",    "xref_XrefMaybe",    "XrefMaybe (5 indexes)"),
    ("xref_Unxref",       "xref_Unxref",       "Unxref (5 indexes)"),
]

with open(meta_path) as f:
    print(f.read().strip())
print()

def fmt(v):
    return f"{v:.1f}" if v is not None else "-"

def fmt_ratio(a, b):
    if a is None or b is None or b == 0:
        return "-"
    return f"{a / b:.2f}x"

for n in sizes:
    print(f"### N = {n}")
    print()
    print("| operation | amc (abt) | amc (match) | AMCC (i) sep | AMCC (ii) -flto | AMCC (iii) single | AMCC(ii)/amc |")
    print("|---|---:|---:|---:|---:|---:|---:|")
    for op, amc_op, label in OPS:
        a_abt = med.get(("amc_abt", amc_op, n))
        a_mat = med.get(("amc_match", amc_op, n))
        c_sep = med.get(("amcc_sep", op, n))
        c_lto = med.get(("amcc_lto", op, n))
        c_sgl = med.get(("amcc_single", op, n))
        print(f"| {label} | {fmt(a_abt)} | {fmt(a_mat)} | {fmt(c_sep)} | {fmt(c_lto)} | {fmt(c_sgl)} | {fmt_ratio(c_lto, a_abt)} |")
    print()
PY

cat "$tmp/table.md"
if [ "$GPROF" = 1 ]; then
  echo "=== gprof AMCC (separate TU) ==="
  cat "$tmp/gprof_amcc_sep.txt"
  echo
  echo "=== gprof AMCC (single TU) ==="
  cat "$tmp/gprof_amcc_single.txt"
  echo
  echo "=== gprof amc ==="
  cat "$tmp/gprof_amc.txt"
fi

if [ -n "$OUT_DIR" ]; then
  mkdir -p "$OUT_DIR"
  cp "$tmp/raw.txt" "$tmp/meta.txt" "$tmp/table.md" "$OUT_DIR/"
  if [ "$GPROF" = 1 ]; then
    cp "$tmp/gprof_amcc_sep.txt" "$tmp/gprof_amcc_single.txt" "$tmp/gprof_amc.txt" "$OUT_DIR/"
  fi
fi
