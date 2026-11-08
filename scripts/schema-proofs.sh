#!/usr/bin/env bash
# The acceptance check (docs/ROUND-1.md, "Acceptance"): for every schema the
# checker accepts, the Lean files `amcc --ssim` writes build — by
# instantiation only, with no `sorry` and the standard axioms — and every
# function the proofs do not cover is listed by name as "not covered".
#
#   scripts/schema-proofs.sh                 every schema in scripts/ssim/
#   scripts/schema-proofs.sh --random S...   also one random schema per seed S
#                                            (scripts/randschema.py)
#
# A schema the checker rejects is reported and skipped (scripts/ssim/ holds
# inputs to other tests too). A schema's files go under Amcc/Generated/ while
# it builds: the checked-in ones must equal what the generator writes; the
# others are removed afterwards. A failure means a per-reftype theorem is too
# narrow: fix the theorem, not the schema.
set -euo pipefail
cd "$(dirname "$0")/.."

seeds=()
only=()
if [ "${1:-}" = --random ]; then shift; seeds=("$@"); fi
# card `tier3-last`: `scripts/schema-proofs.sh <file>.ssim ...` checks only those
if [ "${1:-}" != "" ] && [ "${1:-}" != --random ]; then only=("$@"); fi

lake build >/dev/null
tmp="$(mktemp -d)"
placed=()
cleanup() {
  for f in "${placed[@]+"${placed[@]}"}"; do rm -f "$f"; done
  rm -rf "$tmp"
}
trap cleanup EXIT

# The axioms of every theorem of a schema's namespace, after building it.
axioms_check() {
  local mod="$1" ns="$2"
  cat > "$tmp/Axioms.lean" <<EOF
import Lean
import Amcc.Generated.${mod}Specs
open Lean Elab Command
elab "#axioms_of" : command => do
  let env ← getEnv
  let mut n := 0
  for (c, ci) in env.constants.toList do
    if (\`Generated.${ns}).isPrefixOf c && !c.isInternal then
      if let .thmInfo _ := ci then
        n := n + 1
        for a in (← collectAxioms c) do
          unless [\`\`propext, \`\`Classical.choice, \`\`Quot.sound].contains a do
            IO.println s!"AXIOM {a} in {c}"
  IO.println s!"theorems: {n}"
#axioms_of
EOF
  lake env lean "$tmp/Axioms.lean"
}

check() {
  local spec="$1" stem mod out err
  stem="$(basename "$spec" .ssim)"
  mod="$(echo "${stem:0:1}" | tr a-z A-Z)${stem:1}"
  out="$tmp/s_$stem"
  if ! lake exe amcc --ssim "$spec" --out "$out" >/dev/null 2>"$tmp/err"; then
    err="$(grep -v '^$' "$tmp/err" | grep -v -i 'deprecated\|note:\|warning' | tail -1)"
    echo "schema-proofs: $stem not accepted by the checker: $err"
    return 0
  fi
  for f in "$out"/*.lean; do
    local g="Amcc/Generated/$(basename "$f")"
    if [ -f "$g" ] && git ls-files --error-unmatch "$g" >/dev/null 2>&1; then
      diff -q "$f" "$g" >/dev/null || { echo "schema-proofs: $g differs from what the generator writes"; exit 1; }
    else
      cp "$f" "$g"; placed+=("$g")
    fi
  done
  lake build "Amcc.Generated.${mod}Specs" >/dev/null || { echo "schema-proofs: $stem: the generated Lean does not build"; exit 1; }
  local ax
  ax="$(axioms_check "$mod" "$stem")" || { echo "$ax"; echo "schema-proofs: $stem: the axiom check failed"; exit 1; }
  if echo "$ax" | grep -q '^AXIOM'; then echo "$ax" | grep '^AXIOM'; echo "schema-proofs: $stem: non-standard axioms"; exit 1; fi
  local nthm cov nc
  nthm="$(echo "$ax" | sed -n 's/^theorems: //p')"
  cov="$(grep -c 'call specification in\|internal; proved inside' "Amcc/Generated/${mod}.lean" || true)"
  nc="$(grep -c ' — not covered' "Amcc/Generated/${mod}.lean" || true)"
  # what round 1 leaves unproved: the AVL tree (`Atree`), and the xref of an element with an `Atree` index
  other="$(grep ' — not covered' "Amcc/Generated/${mod}.lean" | grep -v 'Atree' | sed 's/^\* `\([^`]*\)`.*/\1/' | tr '\n' ' ' || true)"
  echo "schema-proofs: $stem OK — $nthm theorems, standard axioms; $cov functions covered, $nc listed as not covered${other:+ (not Atree: $other)}"
}

if [ ${#only[@]} -gt 0 ]; then
  for spec in "${only[@]}"; do check "$spec"; done
  exit 0
fi
for spec in scripts/ssim/*.ssim; do check "$spec"; done
for s in "${seeds[@]+"${seeds[@]}"}"; do
  python3 -I scripts/randschema.py "$s" > "$tmp/rnd$s.ssim"
  check "$tmp/rnd$s.ssim"
done
