#!/usr/bin/env bash
# Runs what a change can affect (docs/METHODOLOGY.md §3).
#   scripts/check.sh          proofs and/or C, from git diff against HEAD
#   scripts/check.sh --full   everything, including sanitizers
set -euo pipefail
cd "$(dirname "$0")/.."

full=0
[[ "${1:-}" == "--full" ]] && full=1
changed="$( (git diff --name-only HEAD; git ls-files --others --exclude-standard) | sort -u)"
want() { [[ $full == 1 ]] || grep -qE "$1" <<<"$changed"; }

if want '\.lean$|lakefile|lean-toolchain|scripts/'; then
  echo "== proofs"
  if grep -rnE '\bsorry\b|\badmit\b|native_decide' Valloc Valloc.lean; then
    echo "forbidden: sorry / admit / native_decide"; exit 1
  fi
  lake build 2>&1 | grep -E "error|Build completed" || true
  lake build >/dev/null
  lake env lean scripts/Axioms.lean | tee /dev/stderr | python3 scripts/check_axioms.py
  python3 scripts/fingerprints.py --check
fi

if want '\.lean$|^alloc\.h$'; then
  echo "== alloc.h matches the Lean text"
  scripts/genc.sh --check
fi

if want '^(alloc\.h|compat/|tests/|CMakeLists\.txt)'; then
  echo "== C"
  cmake -S . -B build -DCMAKE_BUILD_TYPE=RelWithDebInfo >/dev/null
  cmake --build build -j8 >/dev/null
  ctest --test-dir build -LE bench --output-on-failure
  tests/diff.sh 3 5000
fi

if [[ $full == 1 ]]; then
  echo "== sanitizers (see docs/BUILD.md for the machines that run them)"
fi
echo "ok"
