#!/usr/bin/env bash
# Differential test: random streams through alloc.h and the Lean model.
#   tests/diff.sh [SEEDS] [OPS]
set -euo pipefail
cd "$(dirname "$0")/.."
seeds=${1:-50}
ops=${2:-20000}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cc -std=c11 -O2 -Wall -Wextra -Werror tests/diff_c.c -o "$work/diff_c"
lake build vallocmodel >/dev/null
total=0
for s in $(seq 1 "$seeds"); do
  for mode in heap pool mixed; do
    python3 tests/gen_ops.py "$s" "$ops" "$mode" > "$work/ops"
    "$work/diff_c" < "$work/ops" > "$work/c.out"
    .lake/build/bin/vallocmodel < "$work/ops" > "$work/m.out"
    if ! cmp -s "$work/c.out" "$work/m.out"; then
      echo "MISMATCH seed=$s mode=$mode"
      cp "$work/ops" "diff-fail-$s-$mode.ops"
      diff "$work/c.out" "$work/m.out" | head -5 || true
      exit 1
    fi
    total=$((total + $(wc -l < "$work/ops")))
  done
done
echo "diff: $total operations, C and model agree"

# The Lean semantics running alloc.h's Lean text, on short streams (its
# memory is a function, so long streams are slow).
lake build vallocsem >/dev/null
for s in $(seq 1 "$seeds"); do
  for mode in heap pool mixed; do
    python3 tests/gen_ops.py "$s" 300 "$mode" | grep -v '^fail' > "$work/ops"
    .lake/build/bin/vallocmodel < "$work/ops" > "$work/m.out"
    .lake/build/bin/vallocsem < "$work/ops" > "$work/s.out"
    if ! cmp -s "$work/m.out" "$work/s.out"; then
      echo "SEMANTICS MISMATCH seed=$s mode=$mode"
      cp "$work/ops" "sem-fail-$s-$mode.ops"
      exit 1
    fi
  done
done
echo "sem: the Lean semantics of alloc.h agrees with the model"
