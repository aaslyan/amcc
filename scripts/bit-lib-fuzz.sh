#!/usr/bin/env bash
# Differential test for the bit library (card csubset-shl):
# checks parse-back, runs Lean semantics and compiled C (-Wall -Wextra -Werror)
# over all edge cases and random words, and diffs against both Lean and a C
# reference implementation.
#
#   scripts/bit-lib-fuzz.sh [random-words-per-seed] [seeds...]
set -euo pipefail
cd "$(dirname "$0")/.."

n="${1:-500}"
shift 1 2>/dev/null || shift $#
seeds=("$@")
[ ${#seeds[@]} -eq 0 ] && seeds=(1 2 3)
CC="${CC:-cc}"
CFLAGS=(-std=c11 -Wall -Wextra -Werror -O2)

lake build amcc >/dev/null 2>&1
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

for s in "${seeds[@]}"; do
  d="$tmp/$s"
  lake exe amcc --bit-lib-fuzz "$s" "$n" "$d" 2>&1 | grep "^amcc:"
  "$CC" "${CFLAGS[@]}" -o "$d/drv" "$d/driver.c"
  "$d/drv" > "$d/actual.txt"
  if ! diff -q "$d/expected.txt" "$d/actual.txt" >/dev/null; then
    echo "bit-lib-fuzz: seed $s DIFFERS"
    diff "$d/expected.txt" "$d/actual.txt" | head -20
    exit 1
  fi
  echo "bit-lib-fuzz: seed $s: $(wc -l < "$d/expected.txt" | tr -d ' ') answers agree"
done
