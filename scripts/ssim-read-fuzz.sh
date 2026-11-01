#!/usr/bin/env bash
# The ssim reader's and printer's differential test (card ssim-read): random
# rows printed by the model, the lines mutated (shuffled, dropped, repeated
# attributes; numbers at each width's boundary; unknown names, no colon,
# overlong and unsafe strings, "", a wrong tag, whitespace runs), read and
# printed back by the Lean semantics, each answer checked against the model
# (readLine / printLine: the requirement oracle); the compiled C (with and
# without -DAMCC_SPAN_CHECK) makes the same calls and its answers are diffed.
# The planted reader (a u32 field without its width check) must disagree
# with the model on every seed.
#
#   scripts/ssim-read-fuzz.sh [cases-per-seed] [seeds...]
set -euo pipefail
cd "$(dirname "$0")/.."

n="${1:-2000}"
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
  out="$(lake exe amcc --ssim-read-fuzz "$s" "$n" "$d" 2>&1 | grep '^amcc:')"
  echo "$out"
  case "$out" in *"agree with the model"*) ;; *) echo "ssim-read-fuzz: seed $s: failed"; exit 1;; esac
  for chk in "" "-DAMCC_SPAN_CHECK"; do
    "$CC" "${CFLAGS[@]}" $chk -o "$d/drv" "$d/driver.c"
    "$d/drv" > "$d/actual.txt"
    if ! diff -q "$d/expected.txt" "$d/actual.txt" >/dev/null; then
      echo "ssim-read-fuzz: seed $s DIFFERS ${chk}"
      diff "$d/expected.txt" "$d/actual.txt" | head -20
      exit 1
    fi
  done
  echo "ssim-read-fuzz: seed $s: $(wc -l < "$d/expected.txt" | tr -d ' ') answers agree (C and semantics)"
  case "$out" in
    *"reader: 0 disagreements"*) echo "ssim-read-fuzz: seed $s: the planted reader was NOT caught"; exit 1;;
  esac
done
