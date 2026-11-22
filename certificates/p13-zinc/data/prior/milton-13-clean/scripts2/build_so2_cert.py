import pickle, json, sys, glob
import numpy as np
from fractions import Fraction as Fr
from so2tree import SOTree
from so2_exact import tree_value
from so2 import ghat
DEN = 1000
res = pickle.load(open('/tmp/so2_res_a.pkl', 'rb')) + pickle.load(open('/tmp/so2_res_b.pkl', 'rb'))
cands = []
for r in sorted(set(q[0] for q in res)):
    if r <= 1 / 6 + 1e-9:
        continue
    for d in (3, 4, 5):
        rr = [q for q in res if q[0] == r and q[1] == d and q[5] is not None]
        if not rr:
            continue
        b = max(rr, key=lambda q: q[3]); cands.append((r, d, b[3], b[5]))
for f in sorted(glob.glob('/tmp/so2_deep_r*_d*.pkl')):
    r, d, W, x = pickle.load(open(f, 'rb')); cands.append((r, d, W, x))
out = []
for (r, d, W, x) in cands:
    T = SOTree(d, r); q, n, tau = T.unpack(x)
    q = q / np.linalg.norm(q, axis=1, keepdims=True); n = n / np.linalg.norm(n, axis=1, keepdims=True)
    th = 1 / (1 + np.exp(-tau))
    t = dict(den=DEN, quats=[[int(round(v * DEN)) for v in row] for row in q],
             normals=[[int(round(v * DEN)) for v in row] for row in n], fractions=[int(round(v * DEN)) for v in th])
    # guard against zero normals / degenerate quaternions after rounding
    if any(not any(nn) for nn in t['normals']) or any(not any(qq) for qq in t['quats']):
        continue
    a, b = tree_value(t)
    g = Fr(5, 6) * (a + b * Fr(r).limit_denominator(10000))
    print(f"r={r:.4f} depth {d}: float gamma {W:.6f}  exact-rational-tree gamma {float(g):.6f}   alpha'={float(Fr(5,6)*a):.6f} beta'={float(Fr(5,6)*b):.6f}", flush=True)
    t['design_r'] = r; t['depth'] = d
    out.append(t)
json.dump(dict(description="second-order laminate trees for cubic crystals (see SECOND_ORDER_CUBIC.md)", trees=out), open('../certs/so2_trees.json', 'w'))
print("written", len(out), "trees")
