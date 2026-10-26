#!/usr/bin/env bash
# ns/op for round1.ssim's hot operations (docs/BENCH.md): generates the C,
# builds bench/round1_bench.c against it and the verified-allocator runtime
# at -O2, runs it at each size REPS times (default 5; pinned to one core where
# taskset exists), and prints one table of the medians.
#
#   scripts/bench.sh [sizes...]          default: 1000 10000 100000 1000000
#   HOST=server scripts/bench.sh ...     build and run on a Linux host instead
#                                        (in a scratch directory there), and
#                                        add gprof's flat profile at the
#                                        largest size (gcc -pg)
set -euo pipefail
cd "$(dirname "$0")/.."

sizes=("$@")
[ ${#sizes[@]} -eq 0 ] && sizes=(1000 10000 100000 1000000)
CC="${CC:-cc}"

lake build amcc >/dev/null
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
lake exe amcc --ssim scripts/ssim/round1.ssim --out "$tmp/gen" >/dev/null 2>&1
mkdir -p "$tmp/src"
cp "$tmp/gen/round1_gen.c" "$tmp/gen/round1_gen.h" runtime/amcc_alloc.h runtime/valloc.h \
  runtime/amcc_region.c bench/round1_bench.c "$tmp/src/"

# run.sh: build, run every size, print raw lines; with GPROF=1 also profile
cat > "$tmp/src/run.sh" <<'EOF'
set -eu
cd "$(dirname "$0")"
CC="${CC:-cc}"
SRC="round1_gen.c round1_bench.c amcc_region.c"
"$CC" -std=c11 -O2 -Wall -Wextra -Werror -I. -o bench $SRC
PIN=""; command -v taskset >/dev/null 2>&1 && PIN="taskset -c 2"
for r in $(seq "${REPS:-5}"); do for n in "$@"; do $PIN ./bench "$n"; done; done > raw.txt
if [ "${GPROF:-0}" = 1 ]; then
  last=""; for n in "$@"; do last="$n"; done
  "$CC" -std=c11 -O2 -pg -fno-inline-functions-called-once -I. -o bench_pg $SRC
  $PIN ./bench_pg "$last" > /dev/null
  gprof -b -p bench_pg gmon.out | head -30 > gprof.txt
fi
EOF

if [ -n "${HOST:-}" ]; then
  rd="$(ssh "$HOST" mktemp -d)"
  scp -q "$tmp"/src/* "$HOST:$rd/"
  ssh "$HOST" "CC=gcc GPROF=1 REPS=${REPS:-5} sh $rd/run.sh ${sizes[*]}"
  scp -q "$HOST:$rd/raw.txt" "$tmp/raw.txt"
  scp -q "$HOST:$rd/gprof.txt" "$tmp/gprof.txt"
  echo "machine: $(ssh "$HOST" "lscpu | sed -n 's/^Model name: *//p'"); $(ssh "$HOST" "gcc --version | head -1")"
  ssh "$HOST" "rm -rf $rd"
else
  CC="$CC" sh "$tmp/src/run.sh" "${sizes[@]}"
  cp "$tmp/src/raw.txt" "$tmp/raw.txt"
  echo "machine: $(uname -m); $("$CC" --version | head -1)"
fi

# the table: one row per operation, one column per size
awk -v sizes="${sizes[*]}" '
  BEGIN { ns = split(sizes, S, " ") }
  { if (!($1 in seen)) { seen[$1] = 1; ops[++no] = $1 } k = $1 SUBSEP $2; c[k]++; x[k, c[k]] = $3 }
  END {
    for (k in c) {  # the median of the runs
      n = c[k]; for (i = 1; i <= n; i++) a[i] = x[k, i]
      for (i = 2; i <= n; i++) { t = a[i]; for (j = i - 1; j >= 1 && a[j] > t; j--) a[j + 1] = a[j]; a[j + 1] = t }
      v[k] = (n % 2) ? a[(n + 1) / 2] : sprintf("%.1f", (a[n / 2] + a[n / 2 + 1]) / 2)
    }
    printf "| %-26s |", "operation (ns/op)"; for (i = 1; i <= ns; i++) printf " %9s |", S[i]; printf "\n"
    printf "|%s|", "----------------------------"; for (i = 1; i <= ns; i++) printf "%s|", "-----------:"; printf "\n"
    for (j = 1; j <= no; j++) {
      printf "| %-26s |", ops[j]
      for (i = 1; i <= ns; i++) printf " %9s |", v[ops[j], S[i]]
      printf "\n"
    }
  }' "$tmp/raw.txt"
if [ -f "$tmp/gprof.txt" ]; then echo; echo "gprof flat profile at ${sizes[${#sizes[@]}-1]} rows:"; cat "$tmp/gprof.txt"; fi
