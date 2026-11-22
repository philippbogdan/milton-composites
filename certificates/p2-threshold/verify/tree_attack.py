"""Adversarial search for laminate trees with small residual
   D = <(1-chi) r0^2 + chi r1^2>,  r0=Y-3Z+3, r1=Y+3Z-6   (claim: D >= 1/225 for every tree).
Trees: full binary of given depth, every node assigned a class in {X,Y,Z}; free root fraction and
free conditional fractions at every split (the last split goes to the pure phases).  L-BFGS from
random starts, random class patterns.  Reports the smallest D found."""
import sys
import numpy as np
from scipy.optimize import minimize

rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
sig = lambda x: 1 / (1 + np.exp(-np.clip(x, -40, 40)))


def D_of(params, depth, classes):
    # level l has 2^l nodes; params: root logit, then for each internal non-final node two logits
    F = np.array([sig(params[0])]); W = np.array([1.0]); Y = np.zeros(1); Z = np.zeros(1)
    pos = 1
    for l in range(depth):
        m = 2 ** l; cl = classes[l]
        if l == depth - 1:
            F1 = np.zeros(m); F2 = np.ones(m)
        else:
            F1 = F * sig(params[pos:pos + m]); F2 = F + (1 - F) * sig(params[pos + m:pos + 2 * m]); pos += 2 * m
        den = F2 - F1
        ok = den > 1e-14            # a degenerate split (both children equal the parent) carries no change
        w1 = np.where(ok, (F2 - F) / np.where(ok, den, 1.0), 0.5); w2 = 1 - w1
        Fn = np.stack([F1, F2], 1).ravel(); Wn = np.stack([W * w1, W * w2], 1).ravel()
        dF = Fn - np.repeat(F, 2)
        Y = np.repeat(Y, 2) + 25 * dF * np.repeat(cl == 1, 2)
        Z = np.repeat(Z, 2) + 25 * dF * np.repeat(cl == 2, 2)
        F, W = Fn, Wn
    r0 = Y - 3 * Z + 3; r1 = Y + 3 * Z - 6
    assert abs(W.sum() - 1) < 1e-9
    return float(W @ ((1 - F) * r0**2 + F * r1**2))


best = np.inf
for trial in range(int(sys.argv[2]) if len(sys.argv) > 2 else 300):
    depth = int(rng.integers(2, 8))
    classes = [rng.integers(0, 3, 2 ** l) for l in range(depth)]
    if rng.random() < 0.5:   # level-wise patterns
        classes = [np.full(2 ** l, rng.integers(0, 3)) for l in range(depth)]
    npar = 1 + sum(2 * 2 ** l for l in range(depth - 1))
    res = minimize(D_of, rng.normal(0, 1.5, npar), args=(depth, classes), method='L-BFGS-B',
                   options={'maxiter': 400})
    if res.fun < best:
        best = res.fun
        print(f"trial {trial}: depth {depth}  D = {best:.6f}", flush=True)
print(f"smallest D found: {best:.6f}   (proved lower bound 1/225 = {1/225:.6f})")
assert best >= 1 / 225
