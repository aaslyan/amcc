#!/usr/bin/env bash
# Verify that deps/verified-alloc/ contains exactly the kept files recorded in
# deps/verified-alloc.txt (excluding Lake's build directory .lake/), that each
# kept file's git blob SHA-1 matches the recorded upstream commit, and that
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

commit="$(sed -n 's/^commit:[[:space:]]*//p' "$record" | head -1)"
runtime_src="$(sed -n 's/^runtime_valloc_h:[[:space:]]*//p' "$record" | head -1)"
[ -n "$commit" ] || { echo "check-vendored: missing 'commit:' in $record" >&2; exit 1; }
[ -n "$runtime_src" ] || { echo "check-vendored: missing 'runtime_valloc_h:' in $record" >&2; exit 1; }

tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

# Extract expected (blob, path) pairs from `kept:` entries.
awk '/^kept:[[:space:]]+/ { print $2, $3 }' "$record" > "$tmp/expected_pairs"
if [ ! -s "$tmp/expected_pairs" ]; then
  echo "check-vendored: no 'kept:' entries in $record" >&2
  exit 1
fi

awk '{ print $2 }' "$tmp/expected_pairs" | LC_ALL=C sort > "$tmp/expected_files"
(
  cd "$dir"
  find . -path ./.lake -prune -o \( -type f -o -type l \) -print | sed 's|^\./||' | LC_ALL=C sort
) > "$tmp/actual_files"

if ! diff -u "$tmp/expected_files" "$tmp/actual_files" > "$tmp/file_diff"; then
  echo "check-vendored: file list under $dir differs from $record (commit $commit):" >&2
  cat "$tmp/file_diff" >&2
  exit 1
fi

# Verify every kept file's git blob SHA-1 against the recorded commit.
bad=0
while read -r expected_blob relpath; do
  actual_blob="$(git hash-object "$dir/$relpath")"
  if [ "$actual_blob" != "$expected_blob" ]; then
    echo "check-vendored: $dir/$relpath differs from commit $commit" >&2
    echo "  expected: $expected_blob" >&2
    echo "  actual:   $actual_blob" >&2
    bad=1
  fi
done < "$tmp/expected_pairs"
[ "$bad" -eq 0 ] || exit 1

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
