#!/usr/bin/env bash
# The differential test (docs/METHODOLOGY.md §6): random operations on a
# schema's generated API, run by the Lean semantics and by the compiled C on
# the verified allocator, answers compared.
#
#   scripts/fuzz.sh [spec] [ops-per-seed] [seeds...]
#
# Without FAULT, the semantics draws and answers (every allocation granted),
# the C replays, and the two answer files are diffed.
# FAULT=k runs live: the semantics drives the compiled driver step by step,
# the driver's region source refuses every k-th call (salt: the seed), and each
# operation is compared as it runs, under the C allocator's own decisions.
# Many instances on one thread (PHASE-2.md addendum): scripts/ssim/many.ssim at
# 8000 operations reaches about two thousand Book rows, each owning a list and a
# tree, with orders interleaved across them (about 70 s, the reference semantics
# being the cost).
# SAN=1 replays every recorded sequence under ASan and UBSan with gcc on the
# Linux host SAN_HOST (default: server); AddressSanitizer does not run on
# Apple silicon.
set -euo pipefail
cd "$(dirname "$0")/.."

spec="${1:-scripts/ssim/round1.ssim}"
n="${2:-3000}"
shift 2 2>/dev/null || shift $#
seeds=("$@")
[ ${#seeds[@]} -eq 0 ] && seeds=(1 2 3 4 5)
stem="$(basename "$spec" .ssim)"
CC="${CC:-cc}"
CFLAGS=(-std=c11 -Wall -Wextra -Werror -O2)
# small growth steps and chunks, so that faults reach the allocator often
LIVEFLAGS=(-DAMCC_TRACE_ALLOC -DAMCC_GROW_BYTES=4096 -DAMCC_POOL_ROWS=4)

lake build amcc >/dev/null
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

for s in "${seeds[@]}"; do
  d="$tmp/$s"
  lake exe amcc --fuzz "$spec" "$s" "$n" "$d" 2>"$d.log" || { cat "$d.log"; exit 1; }
  if [ -n "${FAULT:-}" ]; then
    "$CC" "${CFLAGS[@]}" "${LIVEFLAGS[@]}" -Iruntime -I"$d" -o "$d/drv" "$d/${stem}_gen.c" "$d/${stem}_driver.c"
    lake exe amcc --fuzz-live "$spec" "$s" "$n" "$FAULT" "$s" "$d/drv" "$d" 2>"$d.log" \
      || { echo "fuzz: seed $s DIFFERS (live, FAULT=$FAULT)"; cat "$d.log"; exit 1; }
    replay=(-DAMCC_GROW_BYTES=4096 -DAMCC_POOL_ROWS=4)
    args="$FAULT $s"
  else
    "$CC" "${CFLAGS[@]}" -Iruntime -I"$d" -o "$d/drv" "$d/${stem}_gen.c" "$d/${stem}_driver.c"
    "$d/drv" < "$d/ops.txt" > "$d/actual.txt"
    if ! diff -q "$d/expected.txt" "$d/actual.txt" >/dev/null; then
      echo "fuzz: seed $s DIFFERS"; diff "$d/expected.txt" "$d/actual.txt" | head -20
      exit 1
    fi
    replay=()
    args=""
  fi
  if [ "${SAN:-0}" = 1 ]; then
    host="${SAN_HOST:-server}"
    rd="/tmp/amcc-fuzz-$$-$s"
    ssh "$host" "mkdir -p $rd"
    scp -q "$d/${stem}_gen.c" "$d/${stem}_gen.h" "$d/${stem}_driver.c" "$d/ops.txt" "$d/expected.txt" \
      runtime/amcc_alloc.h runtime/valloc.h "$host:$rd/"
    ssh "$host" "cd $rd && gcc -std=c11 -g -O1 -fsanitize=address,undefined -fno-sanitize-recover=all \
      -fno-omit-frame-pointer -Wall -Wextra -Werror ${replay[*]+${replay[*]}} -I. -o drv ${stem}_gen.c ${stem}_driver.c \
      && ./drv $args < ops.txt > actual.txt && diff -q expected.txt actual.txt >/dev/null; rc=\$?; rm -rf $rd; exit \$rc" \
      || { echo "fuzz: seed $s FAILS under ASan/UBSan on $host"; exit 1; }
  fi
  cov="$(awk '$1>0' "$d/coverage.txt" | wc -l | tr -d ' ')/$(wc -l < "$d/coverage.txt" | tr -d ' ') functions called"
  never="$(awk '$1==0{print $2}' "$d/coverage.txt" | head -6 | tr '\n' ' ')"
  nnever="$(awk '$1==0' "$d/coverage.txt" | wc -l | tr -d ' ')"
  [ "$nnever" -gt 6 ] && never="${never}… (${nnever} in all)"
  echo "fuzz: seed $s OK — $(tail -1 "$d.log" | sed 's/^amcc: //'); $cov${never:+ (never: $never)}${FAULT:+ (live, region faults every $FAULT)}${SAN:+, ASan/UBSan clean}"
done
