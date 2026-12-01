#!/usr/bin/env python3
"""Random operation streams for the differential test.

usage: gen_ops.py SEED N [MODE]
MODE heap  : heap g with growth and source failures
MODE pool  : heap p with explicit regions, plain allocations and pools
MODE mixed : both (default)
"""
import random
import sys

def main():
    seed = int(sys.argv[1]); n = int(sys.argv[2])
    mode = sys.argv[3] if len(sys.argv) > 3 else "mixed"
    rnd = random.Random(seed)
    out = []
    grow = rnd.choice([0, 4096, 65536, 1 << 20])
    out.append(f"init {grow}")
    npools = 0
    sizes = [1, 7, 8, 15, 16, 17, 24, 31, 32, 48, 64, 100, 127, 128, 129, 200, 255, 256,
             500, 1000, 4000, 4096, 10000, 65536, 200000]
    aligns = [1, 2, 4, 8, 16, 32, 64, 128, 256, 4096, 3, 0]
    if mode in ("pool", "mixed"):
        for _ in range(rnd.randint(1, 3)):
            out.append(f"r {rnd.choice([40, 100, 4096, 65536, 1 << 20])} {rnd.randint(0, 9)}")
    for _ in range(n):
        r = rnd.random()
        if mode in ("heap", "mixed") and r < 0.45:
            if rnd.random() < 0.55:
                sz = rnd.choice(sizes) if rnd.random() < 0.7 else rnd.randint(1, 300000)
                al = rnd.choice(aligns) if rnd.random() < 0.3 else 8
                out.append(f"a {sz} {al}")
            else:
                out.append(f"f {rnd.randint(0, 1 << 30)}")
            if rnd.random() < 0.01:
                out.append(f"fail {rnd.randint(1, 3)}")
        elif mode in ("pool", "mixed"):
            q = rnd.random()
            if q < 0.02:
                out.append(f"r {rnd.choice([100, 4096, 65536, 1 << 18])} {rnd.randint(0, 9)}")
            elif q < 0.25:
                if rnd.random() < 0.55:
                    out.append(f"pa {rnd.choice(sizes)} {rnd.choice(aligns) if rnd.random() < 0.3 else 8}")
                else:
                    out.append(f"pf {rnd.randint(0, 1 << 30)}")
            elif q < 0.27 and npools < 8:
                out.append(f"new {rnd.choice([1, 8, 12, 24, 40, 64, 100, 4096])} "
                           f"{rnd.choice([1, 4, 8, 16, 64])} {rnd.choice([1, 2, 4, 16, 64])}")
                npools += 1
            elif npools > 0:
                j = rnd.randrange(npools)
                t = rnd.random()
                if t < 0.5:
                    out.append(f"qa {j}")
                elif t < 0.9:
                    out.append(f"qf {j} {rnd.randint(0, 1 << 30)}")
                elif t < 0.97:
                    out.append(f"qr {j} {rnd.randint(0, 100)}")
                else:
                    out.append(f"qd {j}")
    print("\n".join(out))

main()
