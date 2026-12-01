#!/usr/bin/env bash
# Verify that deps/verified-alloc/ matches the upstream commit tree recorded in
# deps/verified-alloc.txt (excluding Lake's build directory .lake/), and that
# runtime/valloc.h is identical to the recorded file inside deps/verified-alloc/.
set -euo pipefail
cd "$(dirname "$0")/.."

record="deps/verified-alloc.txt"
dir="deps/verified-alloc"

[ -f "$record" ] || { echo "check-vendored: missing $record" >&2; exit 1; }
[ -d "$dir" ] || { echo "check-vendored: missing $dir" >&2; exit 1; }
if [ -e "$dir/.git" ]; then
  echo "check-vendored: $dir must not contain .git" >&2
  exit 1
fi

expected_tree="$(sed -n 's/^tree:[[:space:]]*//p' "$record" | head -1)"
runtime_src="$(sed -n 's/^runtime_valloc_h:[[:space:]]*//p' "$record" | head -1)"
[ -n "$expected_tree" ] || { echo "check-vendored: missing 'tree:' in $record" >&2; exit 1; }
[ -n "$runtime_src" ] || { echo "check-vendored: missing 'runtime_valloc_h:' in $record" >&2; exit 1; }

tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

git init -q --bare "$tmp/g"
actual_tree="$(
  cd "$dir"
  find . -path ./.lake -prune -o \( -type f -o -type l \) -print0 | \
    GIT_DIR="$tmp/g" GIT_WORK_TREE="$PWD" GIT_INDEX_FILE="$tmp/idx" \
    git -c core.autocrlf=false -c core.filemode=true add -f --pathspec-from-file=- --pathspec-file-nul
  GIT_DIR="$tmp/g" GIT_INDEX_FILE="$tmp/idx" git write-tree
)"

if [ "$actual_tree" != "$expected_tree" ]; then
  echo "check-vendored: $dir tree hash mismatch" >&2
  echo "  expected: $expected_tree (per $record)" >&2
  echo "  actual:   $actual_tree" >&2
  exit 1
fi

if [ ! -f "$dir/$runtime_src" ]; then
  echo "check-vendored: missing $dir/$runtime_src" >&2
  exit 1
fi
if [ ! -f runtime/valloc.h ]; then
  echo "check-vendored: missing runtime/valloc.h" >&2
  exit 1
fi
if ! cmp -s "$dir/$runtime_src" runtime/valloc.h; then
  echo "check-vendored: runtime/valloc.h differs from $dir/$runtime_src" >&2
  exit 1
fi
