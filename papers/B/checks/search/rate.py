"""How fast does the smallest B found approach L? Continuation in b of the best trees of search.py.

For each t, the best tree at each of b = 1e-2, 1e-3, 1e-4 is carried towards smaller b, four steps a decade
down to 1e-5 (thin shares scaled with b), re-optimised at each step (the polish and CMA-ES with small steps),
verified in 50-digit arithmetic, the exponent p in L - B ~ C b^p is fitted on 1e-4 <= b <= 1e-2. Where a
carried tree beats the case file of search.py at b = 1e-2, 1e-3, 1e-4, it is recorded there.

usage: rate.py OUTDIR
"""
import json
import math
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from search import BS, TS, B_mp, Lof, cma_run, describe, evaluate, polish, spec_to_tree, with_fix  # noqa: E402

GRID = [float(f"{10 ** (-2 - k / 4):.3g}") for k in range(13)]        # 1e-2 down to 1e-5, four steps a decade
GRID[4], GRID[8], GRID[12] = 1e-3, 1e-4, 1e-5


def move(x, b_from, b_to):
    x = x.copy()
    for j in range((len(x) - 3) // 4):
        z = x[4 * j + 3]
        if z < math.log(0.05 / 0.95):
            x[4 * j + 3] = z + math.log(b_to / b_from)
        elif z > math.log(0.95 / 0.05):
            x[4 * j + 3] = z - math.log(b_to / b_from)
    return x


def one_t(args):
    outdir, t = args
    if True:
        best = {b: (np.inf, None, None, None) for b in GRID}
        starts = []
        for b in BS:
            with open(os.path.join(outdir, f"case_b{b:g}_t{t:g}.json")) as fh:
                d = json.load(fh)
            e = d["best"]
            starts.append((b, [tuple(nd) for nd in e["nodes"]], np.array(e["x"])))
        for b0, nodes, x0 in starts:
            i0 = GRID.index(b0)
            for direction in (1,):                      # towards smaller b
                x, bprev = x0, b0
                i = i0
                while 0 <= i < len(GRID):
                    b = GRID[i]
                    x = move(x, bprev, b)
                    x, Bv = polish(nodes, x, b, t, rounds=2)
                    for k in range(3):
                        x2, B2, _ = cma_run(nodes, x, (0.01, 0.03, 0.1)[k], b, t, 6000, 77 + k)
                        x2, B2 = polish(nodes, x2, b, t, rounds=1)
                        if B2 < Bv:
                            x, Bv = x2, B2
                    Bm = float(B_mp(nodes, x, b, t)[0])
                    if Bm < best[b][0]:
                        best[b] = (Bm, f"rate.py: carried from the best tree at b={b0:g}", nodes, x.copy())
                    bprev = b
                    i += direction
        L = Lof(t)
        rows = [(b, best[b][0], L - best[b][0]) for b in GRID]
        # where this beats the case file of search.py, record the tree there
        for b in BS:
            path = os.path.join(outdir, f"case_b{b:g}_t{t:g}.json")
            with open(path) as fh:
                d = json.load(fh)
            Bm, name, nodes, x = best[b]
            if Bm < d["best"]["B_mp50"]:
                d["best"] = {"seed": name, "B_mp50": Bm, "x": x.tolist(), "nodes": [list(nd) for nd in nodes],
                             "tree": describe(with_fix(spec_to_tree(nodes, x), x, b))}
                with open(path, "w") as fh:
                    json.dump(d, fh, indent=1)
        fit = [(math.log(b), math.log(dl)) for b, _, dl in rows if 1e-4 <= b <= 1e-2 and dl > 0]
        p = np.polyfit([u for u, _ in fit], [v for _, v in fit], 1)[0] if len(fit) >= 2 else float("nan")
        return t, {"L": L, "rows": [{"b": b, "B": Bm, "L_minus_B": dl, "per_sqrt_b": dl / math.sqrt(b)} for b, Bm, dl in rows],
                   "exponent_fit_1e-4_to_1e-2": p}


def main(outdir):
    from multiprocessing import Pool
    report = {}
    with Pool(3) as pool:
        for t, rep in pool.map(one_t, [(outdir, t) for t in TS]):
            report[str(t)] = rep
            print(f"t={t:g}  L={rep['L']:.6f}  fitted exponent of L-B on 1e-4 <= b <= 1e-2: {rep['exponent_fit_1e-4_to_1e-2']:.3f}", flush=True)
            for r in rep["rows"]:
                b, Bm, dl = r["b"], r["B"], r["L_minus_B"]
                print(f"    b={b:<7g} smallest B={Bm:.8f}  L-B={dl:+.3e}  (L-B)/sqrt(b)={dl / math.sqrt(b):+.4f}  (L-B)/b={dl / b:+.3f}", flush=True)
    with open(os.path.join(outdir, "rate.json"), "w") as fh:
        json.dump(report, fh, indent=1)


if __name__ == "__main__":
    main(sys.argv[1])
