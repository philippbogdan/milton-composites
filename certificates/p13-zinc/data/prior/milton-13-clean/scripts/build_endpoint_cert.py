import pickle, json, sys
from pathlib import Path
import numpy as np
from endpoint3 import value
name = sys.argv[1]; DEN = int(sys.argv[2])
d = pickle.load((Path(__file__).parent / f'endpoint3_{name}.pkl').open('rb'))
C = d['C']; res = [r for r in d['res'] if np.isfinite(r[3])]
out = []
for side in (1, -1):
    for eta in (1, -1):
        rr = [r for r in res if r[0] == side and r[1] == eta]
        best = min(rr, key=lambda r: r[3]) if eta > 0 else max(rr, key=lambda r: r[3])
        x = best[6].copy()
        q = x[:4] / np.linalg.norm(x[:4]); w = x[4:7] / np.linalg.norm(x[4:7]); th = 1 / (1 + np.exp(-x[7])); n = x[8:11] / np.linalg.norm(x[8:11])
        qi = [int(round(v * DEN)) for v in q]; wi = [int(round(v * DEN)) for v in w]; ni = [int(round(v * DEN)) for v in n]
        thi = int(round(th * DEN))
        # float value at the rounded parameters
        xr = np.concatenate([np.array(qi, float), np.array(wi, float), [np.log(thi / (DEN - thi))], np.array(ni, float)])
        g, xJ, xD, A = value(C, xr, side, eta)
        print(f"side {side:+d} eta {eta:+d}: optimised b={best[3]:.8f}  rounded b={xD:.8f}  m={xD/2:.8f}")
        out.append(dict(side=side, eta=eta, quat=qi, axis=wi, theta=[thi, DEN], root_normal=ni))
json.dump(dict(crystal="C = I + (z h^T + h z^T)/3 (Kelvin)", structures=out), (Path(__file__).resolve().parents[1] / 'certs' / f'endpoint_{name}.json').open('w'))
