#!/usr/bin/env bash
# The span differential test (card csubset-bytespan): random calls of a
# program over three byte arrays, every span form, in and out of bounds, run
# by the Lean semantics; the calls it answers are replayed by the compiled C
# (with and without -DAMCC_SPAN_CHECK) and the answers diffed. Calls the
# semantics rejects out of bounds (Err.span) are undefined in C: counted,
# not run.
#
#   scripts/span-fuzz.sh [calls-per-seed] [seeds...]
set -euo pipefail
cd "$(dirname "$0")/.."

n="${1:-2000}"
shift 1 2>/dev/null || shift $#
seeds=("$@")
[ ${#seeds[@]} -eq 0 ] && seeds=(1 2 3)
CC="${CC:-cc}"
CFLAGS=(-std=c11 -Wall -Wextra -Werror -O2 -Iruntime)

lake build amcc >/dev/null 2>&1
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

for s in "${seeds[@]}"; do
  d="$tmp/$s"
  lake exe amcc --span-fuzz "$s" "$n" "$d" 2>&1 | grep "^amcc:"
  for chk in "" "-DAMCC_SPAN_CHECK"; do
    "$CC" "${CFLAGS[@]}" $chk -o "$d/drv" "$d/driver.c" runtime/amcc_region.c
    "$d/drv" > "$d/actual.txt"
    if ! diff -q "$d/expected.txt" "$d/actual.txt" >/dev/null; then
      echo "span-fuzz: seed $s DIFFERS ${chk}"
      diff "$d/expected.txt" "$d/actual.txt" | head -20
      exit 1
    fi
  done
  echo "span-fuzz: seed $s: $(wc -l < "$d/expected.txt" | tr -d ' ') answers agree"
done
