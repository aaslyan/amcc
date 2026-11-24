#!/usr/bin/env bash
# The axiom check and the statement fingerprints (docs/METHODOLOGY.md §7).
#
#   scripts/statements.sh           check: standard axioms only, statements unchanged
#   scripts/statements.sh --update  rewrite docs/STATEMENTS.txt (a change to a
#                                   stated fact is a decision: record its reason
#                                   in the commit)
set -euo pipefail
cd "$(dirname "$0")/.."
lake build >/dev/null
lake build amcc >/dev/null
out="$(mktemp)"; cap="$(mktemp)"; trap 'rm -f "$out" "$cap"' EXIT
.lake/build/bin/amcc --manifest > "$cap"
lake env lean scripts/Statements.lean > "$out" 2>&1
if grep -q '^AXIOM' "$out"; then grep '^AXIOM' "$out"; echo "statements: non-standard axioms"; exit 1; fi
count="$(grep '^statements:' "$out" | sed 's/^statements: //')"
grep -v '^statements:' "$out" > "$out.f"; mv "$out.f" "$out"
if [ "${1:-}" = --update ]; then
  cp "$out" docs/STATEMENTS.txt
  cp "$cap" docs/CAPABILITIES.tsv
  echo "statements: docs/STATEMENTS.txt and docs/CAPABILITIES.tsv updated ($count)"
  exit 0
fi
if ! diff -u docs/STATEMENTS.txt "$out"; then echo "statements: a stated fact changed (scripts/statements.sh --update, and say why)"; exit 1; fi
if ! diff -u docs/CAPABILITIES.tsv "$cap"; then echo "statements: docs/CAPABILITIES.tsv drifted (scripts/statements.sh --update)"; exit 1; fi
echo "statements: axioms standard ($count), $(grep -c ' :$' "$out") call specifications unchanged, capabilities manifest current"
