"""Select the laminate trees that determine the inner shear interval of the example crystal
C = I + (z h^T + h z^T)/3 at chosen bulks, round their parameters to rationals and write them
for exact verification by certs/verify_inner_example.py."""
import pickle, json, sys
from pathlib import Path
import numpy as np
from fractions import Fraction
from inner import hull_edge

recs = []
for f in sys.argv[1:]:
    recs += pickle.load(open(f, 'rb'))
targets = [Fraction(2, 5), Fraction(1, 2), Fraction(2, 3), Fraction(5, 6), Fraction(14, 15)]   # a = 3k
DEN = 10 ** 5

def active(pts, xa):
    """indices of the one or two points realising hull_edge(pts, xa)."""
    pts = np.asarray(pts)
    best = (np.inf, None)
    ok = np.where(pts[:, 0] <= xa)[0]; hi = np.where(pts[:, 0] > xa)[0]
    for i in ok:
        if pts[i, 1] < best[0]:
            best = (pts[i, 1], (i,))
        for j in hi:
            lam = (xa - pts[i, 0]) / (pts[j, 0] - pts[i, 0])
            v = (1 - lam) * pts[i, 1] + lam * pts[j, 1]
            if v < best[0]:
                best = (v, (i, j))
    return best

chosen = {}
for a in targets:
    af = float(a)
    for eta in (1, -1):
        for eps in (1, -1):
            sub = [r for r in recs if r['eps'] == eps and r['eta'] == eta]
            val, idx = active([(r['x'], r['y']) for r in sub], af ** eps)
            if idx is None:
                continue
            for i in idx:
                r = sub[i]
                chosen[(eps, eta, r['r'], r['depth'], r['root'], r['seed'])] = r
out = []
for key, r in sorted(chosen.items(), key=lambda kv: str(kv[0])):
    d = r['depth']; nl = 2 ** d; nn = nl - 1
    par = np.asarray(r['par'])
    q = par[:4 * nl].reshape(nl, 4); n = par[4 * nl:4 * nl + 3 * nn].reshape(nn, 3); tau = par[4 * nl + 3 * nn:4 * nl + 4 * nn]
    q = q / np.linalg.norm(q, axis=1, keepdims=True)
    n = n / np.linalg.norm(n, axis=1, keepdims=True)
    th = 1 / (1 + np.exp(-tau))
    item = dict(eps=r['eps'], eta=r['eta'], depth=d, root=r['root'],
                quats=[[int(round(v * DEN)) for v in row] for row in q],
                normals=[[int(round(v * DEN)) for v in row] for row in n],
                fractions=[int(round(v * DEN)) for v in th], den=DEN)
    if r['root'] == 'F':
        nr = par[4 * nl + 4 * nn:]; nr = nr / np.linalg.norm(nr)
        item['root_normal'] = [int(round(v * DEN)) for v in nr]
    out.append(item)
json.dump(dict(crystal="C = I + (z h^T + h z^T)/3, z=(1,1,1,0,0,0), h=(1,-1,0,0,0,0) (Kelvin); only normal components are coupled",
               targets=[[t.numerator, t.denominator] for t in targets], trees=out),
          (Path(__file__).resolve().parents[1] / 'certs' / 'inner_example.json').open('w'))
print("selected", len(out), "trees")
