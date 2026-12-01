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
# card `tier3-last`: `scripts/schema-proofs.sh <file>.ssim ...` checks only those
if [ "${1:-}" = --random ]; then shift; seeds=("$@")
elif [ "${1:-}" != "" ]; then only=("$@"); fi

./scripts/check-vendored.sh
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
import Amcc.Generated.${mod}Store
import Amcc.Generated.${mod}C17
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

emit_c17_module() {
  local mod="$1" ns="$2" dest="$3"
  cat > "$dest" <<EOF
import Amcc.Generated.${mod}
import Amcc.Codegen.FastCheck

set_option maxRecDepth 100000
set_option maxHeartbeats 1600000

namespace Generated.${ns}

theorem c17_wf_ok : program.wf = true :=
  Codegen.FastCheck.wf_of_wfFast (by decide)

theorem c17_safety_ok : Codegen.CCompileProof.C17Ok program = true :=
  Codegen.FastCheck.c17Ok_of_wf_and_extra c17_wf_ok (by decide)

theorem c17_readback_ok :
    ∃ q, (q = program ∨ q = Codegen.PrintParseProof.normU8Band program) ∧
      q.wf = true ∧
      Codegen.CCompileProof.C17Ok q = true ∧
      (∀ d m fn args, Amcc.Logic.callAt q d m fn args = Amcc.Logic.callAt program d m fn args) ∧
      Codegen.Parse.program2 q.hosts
        (Codegen.Parse.headerBody (Codegen.header program))
        (Codegen.Parse.implBody q.structs (Codegen.impl program)) = some q := by
  first
  | exact Codegen.FastCheck.program2_print_roundtrip_any_direct c17_wf_ok c17_safety_ok (by decide)
  | exact Codegen.FastCheck.program2_print_roundtrip_any_norm c17_wf_ok c17_safety_ok (by decide)

end Generated.${ns}
EOF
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
  local c17f="Amcc/Generated/${mod}C17.lean"
  local c17tmp="$tmp/${mod}C17.lean"
  emit_c17_module "$mod" "$stem" "$c17tmp"
  if [ -f "$c17f" ] && git ls-files --error-unmatch "$c17f" >/dev/null 2>&1; then
    diff -q "$c17tmp" "$c17f" >/dev/null || { echo "schema-proofs: $c17f differs from what emit_c17_module writes"; exit 1; }
  else
    cp "$c17tmp" "$c17f"; placed+=("$c17f")
  fi
  lake build "Amcc.Generated.${mod}Specs" "Amcc.Generated.${mod}Store" "Amcc.Generated.${mod}C17" >/dev/null || { echo "schema-proofs: $stem: the generated Lean, Store, or kernel C17/readback proofs do not build"; exit 1; }
  local cov_out
  cov_out="$(./scripts/store-coverage.sh --gen-dir Amcc/Generated "$spec")" || { echo "schema-proofs: $stem: store coverage check failed"; exit 1; }
  local ax
  ax="$(axioms_check "$mod" "$stem")" || { echo "$ax"; echo "schema-proofs: $stem: the axiom check failed"; exit 1; }
  if echo "$ax" | grep -q '^AXIOM'; then echo "$ax" | grep '^AXIOM'; echo "schema-proofs: $stem: non-standard axioms"; exit 1; fi
  local nthm cov nc
  nthm="$(echo "$ax" | sed -n 's/^theorems: //p')"
  cov="$(grep -c 'call specification in\|internal; proved inside' "Amcc/Generated/${mod}.lean" || true)"
  nc="$(grep -c ' — not covered' "Amcc/Generated/${mod}.lean" || true)"
  # what round 1 leaves unproved: the AVL tree (`Atree`), and the xref of an element with an `Atree` index
  other="$(grep ' — not covered' "Amcc/Generated/${mod}.lean" | grep -v 'Atree' | sed 's/^\* `\([^`]*\)`.*/\1/' | tr '\n' ' ' || true)"
  echo "schema-proofs: $stem OK — $nthm theorems (incl. kernel C17/readback), standard axioms; $cov functions covered, $nc listed as not covered${other:+ (not Atree: $other)}"
  echo "$cov_out"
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
