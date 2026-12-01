#!/usr/bin/env python3
"""Reads `#print axioms` output on stdin; fails on any axiom other than
propext, Classical.choice, Quot.sound."""
import re
import sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
bad = False
for line in sys.stdin:
    line = line.strip()
    if not line:
        continue
    if "does not depend on any axioms" in line:
        continue
    m = re.search(r"depends on axioms: \[(.*)\]", line)
    if not m:
        print(f"unexpected: {line}")
        bad = True
        continue
    axs = {a.strip() for a in m.group(1).split(",")}
    if not axs <= ALLOWED:
        print(f"non-standard axioms: {line}")
        bad = True
sys.exit(1 if bad else 0)
