#!/usr/bin/env bash
# Regenerate (default) or check (--check) the generated section of alloc.h.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build genc >/dev/null
python3 - "$@" <<'PY'
import subprocess, sys
p = "alloc.h"
s = open(p).read()
b = s.index("/* BEGIN GENERATED */\n\n") + len("/* BEGIN GENERATED */\n\n")
e = s.index("\n/* END GENERATED */")
gen = subprocess.run([".lake/build/bin/genc"], capture_output=True, text=True, check=True).stdout
if "--check" in sys.argv:
    if s[b:e] != gen:
        print("alloc.h differs from the Lean text; run scripts/genc.sh")
        sys.exit(1)
else:
    open(p, "w").write(s[:b] + gen + s[e:])
PY
