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
out="$(mktemp)"; trap 'rm -f "$out"' EXIT
lake env lean scripts/Statements.lean > "$out" 2>&1
if grep -q '^AXIOM' "$out"; then grep '^AXIOM' "$out"; echo "statements: non-standard axioms"; exit 1; fi
count="$(grep '^statements:' "$out" | sed 's/^statements: //')"
grep -v '^statements:' "$out" > "$out.f"; mv "$out.f" "$out"
if [ "${1:-}" = --update ]; then cp "$out" docs/STATEMENTS.txt; echo "statements: docs/STATEMENTS.txt updated ($count)"; exit 0; fi
if ! diff -u docs/STATEMENTS.txt "$out"; then echo "statements: a stated fact changed (scripts/statements.sh --update, and say why)"; exit 1; fi
echo "statements: axioms standard ($count), $(grep -c ' :$' "$out") call specifications unchanged"
