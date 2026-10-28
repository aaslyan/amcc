#!/bin/sh
# Regenerate the checked-in schemas' Lean files (round1, wide, many) into Amcc/Generated.
set -e
for st in round1 wide many; do
  tmp="$(mktemp -d)"
  lake exe amcc --ssim "scripts/ssim/$st.ssim" --out "$tmp" 2>/dev/null
  cp "$tmp"/*.lean Amcc/Generated/
  rm -rf "$tmp"
done
