#!/usr/bin/env bash
# The span library's differential test (card span-lib): random cases over
# the library functions, aimed at the parsers' edges, run by the Lean
# semantics; the compiled C (with and without -DAMCC_SPAN_CHECK) makes the
# same calls and its answers are diffed, and each parse, find and comparison
# is checked against a reference in __uint128_t written from the
# requirement. Then the planted parser (no overflow test) is checked against
# the same reference, which must catch it.
#
#   scripts/span-lib-fuzz.sh [cases-per-seed] [seeds...]
set -euo pipefail
cd "$(dirname "$0")/.."

n="${1:-1000}"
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
  lake exe amcc --span-lib-fuzz "$s" "$n" "$d" 2>&1 | grep "^amcc:"
  for chk in "" "-DAMCC_SPAN_CHECK"; do
    "$CC" "${CFLAGS[@]}" $chk -o "$d/drv" "$d/driver.c"
    if ! "$d/drv" > "$d/actual.txt" 2> "$d/ref.txt"; then
      echo "span-lib-fuzz: seed $s: the reference disagrees ${chk}"
      cat "$d/ref.txt"
      exit 1
    fi
    if ! diff -q "$d/expected.txt" "$d/actual.txt" >/dev/null; then
      echo "span-lib-fuzz: seed $s DIFFERS ${chk}"
      diff "$d/expected.txt" "$d/actual.txt" | head -20
      exit 1
    fi
  done
  echo "span-lib-fuzz: seed $s: $(wc -l < "$d/expected.txt" | tr -d ' ') answers agree;" \
    "$(tail -1 "$d/ref.txt")"
  "$CC" "${CFLAGS[@]}" -DPLANTED -o "$d/drv-planted" "$d/driver.c"
  if "$d/drv-planted" > /dev/null 2> "$d/planted.txt"; then
    echo "span-lib-fuzz: seed $s: the planted parser was NOT caught"
    exit 1
  fi
  echo "span-lib-fuzz: seed $s: planted parser caught: $(tail -1 "$d/planted.txt")"
done
