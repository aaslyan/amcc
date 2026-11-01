#!/usr/bin/env bash
# The uint8_t differential test (Print.wrapU8, Codegen.IntC): random functions
# of three uint8_t parameters over every u8 arithmetic and bitwise operator,
# run by the Lean semantics (Amcc/Gen/U8Fuzz.lean, which also checks that the
# program parses back and the planted text does not); the answers are replayed
# by the compiled C, printed by the printer (must agree on every call) and by
# the planted printer, the one before the (uint8_t) cast (must differ).
#
#   scripts/u8-fuzz.sh [functions] [calls-per-function] [seeds...]
set -euo pipefail
cd "$(dirname "$0")/.."

nf="${1:-200}"
nc="${2:-50}"
shift 2 2>/dev/null || shift $#
seeds=("$@")
[ ${#seeds[@]} -eq 0 ] && seeds=(1 2 3)
CC="${CC:-cc}"
CFLAGS=(-std=c11 -Wall -Wextra -Werror -Wno-unused-parameter -Wno-tautological-compare -O2)

lake build Amcc.Gen.U8Fuzz >/dev/null 2>&1
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

for s in "${seeds[@]}"; do
  d="$tmp/$s"
  lake env lean --run Amcc/Gen/U8Fuzz.lean "$s" "$nf" "$nc" "$d"
  # The planted text draws the compiler's own warnings (a narrowed int): -w.
  "$CC" "${CFLAGS[@]}" -DPROG='"prog.c"' -o "$d/prog" "$d/driver.c"
  "$CC" -std=c11 -O2 -w -DPROG='"planted.c"' -o "$d/planted" "$d/driver.c"
  "$d/prog" > "$d/prog.txt"
  "$d/planted" > "$d/planted.txt"
  if ! diff -q "$d/expected.txt" "$d/prog.txt" >/dev/null; then
    echo "u8-fuzz: seed $s: the printed C DIFFERS from the semantics"
    diff "$d/expected.txt" "$d/prog.txt" | head -20
    exit 1
  fi
  bad="$(diff "$d/expected.txt" "$d/planted.txt" | grep -c '^>' || true)"
  if [ "$bad" -eq 0 ]; then
    echo "u8-fuzz: seed $s: the planted printer (no cast) was NOT caught"
    exit 1
  fi
  echo "u8-fuzz: seed $s: $(wc -l < "$d/expected.txt" | tr -d ' ') answers agree; planted printer caught on $bad"
done
