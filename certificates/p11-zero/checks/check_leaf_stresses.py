"""Leaf stresses of the layered tree (finite-K comparison solid), computed by
descending the tree with direct layer solves.  Checks, for trace-free mean
stress T:
  * tractions match at every split, stress vanishes in the void;
  * solid weights sum to f;
  * sum_leaves weight * sigma:Cs^{-1} sigma = |T|^2/(2 G(f,K))     (eq. (3));
  * the same with the deviatoric cost only is <= that value, and tends to
    |T|^2 (2-f)/(2 mu f) as K -> infinity (the incompressible test cost);
  * leaf stresses stay bounded as K -> infinity.
Run: python3 check_leaf_stresses.py
"""
import numpy as np
from check_algebra import voigt, unvoigt, BASIS, iso, apply, ang, normal

def split(Ca, Cb, p, n, E):
    """strains in the two layers for mean strain E (fraction p of Ca)."""
    M = np.zeros((2, 2)); r = (apply(Ca, E) - apply(Cb, E)) @ n
    for i, e in enumerate(np.eye(2)):
        J = 0.5 * (np.outer(e, n) + np.outer(n, e))
        M[:, i] = ((1 - p) * apply(Ca, J) + p * apply(Cb, J)) @ n
    a = np.linalg.solve(M, -r)
    J = 0.5 * (np.outer(a, n) + np.outer(n, a))
    return E + (1 - p) * J, E - p * J
def lam(Ca, Cb, p, n):
    C = np.zeros((3, 3))
    for j, E in enumerate(BASIS):
        Ea, Eb = split(Ca, Cb, p, n, E)
        C[:, j] = voigt(p * apply(Ca, Ea) + (1 - p) * apply(Cb, Eb))
    return C

def tree(f, K, mu, T):
    Cs = iso(K, mu); Z = np.zeros((3, 3))
    f1, f2 = f / 3, 2 * f / 3
    p1, p2, p3 = f1, (f2 - f1) / (1 - f1), (f - f2) / (1 - f2)
    dirs = {'h': 0.0, 'v': 60.0, 'w': -60.0}
    # the two core variants (stage-1 tangent, stage-2 tangent)
    variants = [('w', 'v'), ('v', 'w')]
    C1 = {a: lam(Cs, Z, p1, normal(ang(dirs[a]))) for a in 'vw'}
    C2 = {(a, b): lam(Cs, C1[a], p2, normal(ang(dirs[b]))) for (a, b) in variants}
    assert np.abs(C2[variants[0]] - C2[variants[1]]).max() < 1e-9
    Ccore = C2[variants[0]]
    C3 = lam(Cs, Ccore, p3, normal(ang(0.0)))
    G = mu * f * K / ((2 - f) * K + 2 * (1 - f) * mu)
    kap = f * K * mu / ((1 - f) * K + mu)
    Td = T - 0.5 * np.trace(T) * np.eye(2)
    E = Td / (2 * G) + np.trace(T) / (4 * kap) * np.eye(2)   # root strain C3^{-1} T (C3 isotropic)
    assert np.abs(apply(C3, E) - T).max() < 1e-9          # isotropic root: stress is T
    leaves = []; maxjump = 0.0
    nh = normal(ang(0.0))
    E3s, Ecore = split(Cs, Ccore, p3, nh, E)
    s3, score = apply(Cs, E3s), apply(Ccore, Ecore)
    maxjump = max(maxjump, np.abs((s3 - score) @ nh).max())
    leaves.append((p3, s3))
    for (a, b) in variants:                               # equal halves, same strain, same stress
        nb = normal(ang(dirs[b])); na = normal(ang(dirs[a]))
        E2s, E1 = split(Cs, C1[a], p2, nb, Ecore)
        s2, s1m = apply(Cs, E2s), apply(C1[a], E1)
        maxjump = max(maxjump, np.abs((s2 - s1m) @ nb).max(), np.abs(apply(C2[(a, b)], Ecore) - score).max())
        leaves.append((0.5 * (1 - p3) * p2, s2))
        E1s, Evoid = split(Cs, Z, p1, na, E1)
        s1 = apply(Cs, E1s)
        maxjump = max(maxjump, np.abs(s1 @ na).max())     # traction-free against the void
        ta = ang(dirs[a])
        maxjump = max(maxjump, np.abs(s1 - (ta @ s1 @ ta) * np.outer(ta, ta)).max())   # uniaxial along the sheet
        leaves.append((0.5 * (1 - p3) * (1 - p2) * p1, s1))
    wsum = sum(wt for wt, _ in leaves)
    mean = sum(wt * s for wt, s in leaves)
    Sinv = np.linalg.inv(Cs)
    cost = sum(wt * voigt(s) @ Sinv @ voigt(s) for wt, s in leaves)
    dev = lambda s: s - 0.5 * np.trace(s) * np.eye(2)
    cost_dev = sum(wt * (dev(s) ** 2).sum() / (2 * mu) for wt, s in leaves)
    smax = max(np.abs(s).max() for _, s in leaves)
    ideal = (Td ** 2).sum() / (2 * G) + np.trace(T) ** 2 / (4 * kap)      # T : C3^{-1} T
    detavg = sum(wt * np.linalg.det(s) for wt, s in leaves)
    return dict(G=G, kap=kap, wsum=wsum, mean_err=np.abs(mean - T).max(), jump=maxjump, cost=cost, cost_dev=cost_dev, smax=smax,
                ideal=ideal, detavg=detavg)

mu = 1.0
for T in [np.array([[1.0, 0.0], [0.0, -1.0]]), np.array([[0.0, 1.0], [1.0, 0.0]]), np.array([[0.6, -0.8], [-0.8, -0.6]])]:
    T2 = (T ** 2).sum()
    for f in [0.3, 0.6, 0.9025]:
        for K in [1.0, 10.0, 1e3, 1e6]:
            o = tree(f, K, mu, T)
            assert abs(o['wsum'] - f) < 1e-12 and o['mean_err'] < 1e-8 and o['jump'] < 1e-8
            assert abs(o['cost'] - T2 / (2 * o['G'])) < 1e-7 * T2 / (2 * o['G'])
            assert o['cost_dev'] <= o['cost'] * (1 + 1e-12)
            assert abs(o['detavg'] - np.linalg.det(T)) < 1e-8          # leaf determinants average to det T
        print("T=%s f=%.4f: K=1e6: cost=%.6f, dev-only cost=%.6f, |T|^2(2-f)/(2 mu f)=%.6f, max|leaf stress|/|T| = %.3f" % (
            T.flatten().round(1).tolist(), f, o['cost'], o['cost_dev'], T2 * (2 - f) / (2 * mu * f), o['smax'] / np.sqrt(T2)))
print("leaf-stress checks passed: tractions match, void stress zero, weights sum to f, cost = |T|^2/(2G)")

# general symmetric root stress (used in ZERO_BULK.md): cost T:C3^{-1}T, at most |T|^2/(2G) when K >= mu
rng = np.random.default_rng(5); worst = 0.0
for trial in range(200):
    A = rng.normal(size=(2, 2)); T = 0.5 * (A + A.T)
    if trial < 3: T = [np.eye(2), np.diag([1.0, 0.0]), np.array([[2.0, 1.0], [1.0, -0.5]])][trial]
    f = rng.uniform(0.05, 0.97); K = 10 ** rng.uniform(0, 5)
    o = tree(f, K, 1.0, T); T2 = (T ** 2).sum()
    assert abs(o['wsum'] - f) < 1e-12 and o['mean_err'] < 1e-7 * (1 + K) and o['jump'] < 1e-7 * (1 + K)
    assert abs(o['cost'] - o['ideal']) < 1e-6 * o['ideal'] and o['ideal'] <= T2 / (2 * o['G']) * (1 + 1e-12)
    assert o['kap'] >= o['G'] and abs(o['detavg'] - np.linalg.det(T)) < 1e-6 * (1 + T2)
    worst = max(worst, o['ideal'] / (T2 / (2 * o['G'])))
print("general symmetric T (200 random f, K>=mu, T): cost = T:C3^{-1}T <= |T|^2/(2G); max ratio %.4f; leaf determinants average to det T" % worst)

# statics-only leaf stresses (no comparison solid): T = alpha e1e1 + beta vv + gamma ww
def statics_cost(f, T, mu=1.0):
    e1 = ang(0.0); v = ang(60.0); w = ang(-60.0)
    p1, p2, p3 = f / 3, f / (3 - f), f / (3 - 2 * f)
    M = np.column_stack([voigt(np.outer(e1, e1)), voigt(np.outer(v, v)), voigt(np.outer(w, w))])
    al, be, ga = np.linalg.solve(M, voigt(T))
    ee, vv, ww = np.outer(e1, e1), np.outer(v, v), np.outer(w, w)
    leaves = [(p3, ga * ww + be * vv + (al / p3) * ee),
              (0.5 * (1 - p3) * p2, ga * ww + (be / p2) * vv), (0.5 * (1 - p3) * (1 - p2) * p1, (ga / p1) * ww),      # '+' band
              (0.5 * (1 - p3) * p2, be * vv + (ga / p2) * ww), (0.5 * (1 - p3) * (1 - p2) * p1, (be / p1) * vv)]      # '-' band
    dev = lambda x: x - 0.5 * np.trace(x) * np.eye(2)
    mean = sum(wt * x for wt, x in leaves)
    return sum(wt * (dev(x) ** 2).sum() / (2 * mu) for wt, x in leaves), np.abs(mean - T).max(), sum(wt for wt, _ in leaves)
worst = 0.0
for trial in range(300):
    A = rng.normal(size=(2, 2)); T = 0.5 * (A + A.T)
    if trial % 2 == 0: T = T - 0.5 * np.trace(T) * np.eye(2)          # half of the trials trace-free
    Td = T - 0.5 * np.trace(T) * np.eye(2)
    f = rng.uniform(0.02, 0.98)
    c, merr, wsum = statics_cost(f, T)
    pred = (Td ** 2).sum() * (2 - f) / (2 * f) + np.trace(T) ** 2 * (1 - f) / (4 * f)
    worst = max(worst, abs(c - pred) / pred, merr, abs(wsum - f))
    assert c <= (T ** 2).sum() * (2 - f) / (2 * f) * (1 + 1e-12)
    for K in (0.05, 1.0, 3.0, 1e3):                                    # the tree solve gives the same stresses for every K
        o = tree(f, K, 1.0, T)
        worst = max(worst, abs(o['cost_dev'] - c) / c)
print("statics-only leaf stresses (300 random f, symmetric T, half of them trace-free): mean T, weights f, deviatoric cost = |T_d|^2(2-f)/(2 mu f) + (tr T)^2(1-f)/(4 mu f) <= (2-f)|T|^2/(2 mu f), equal to the tree solve at K = 0.05, 1, 3, 1e3; max err %.1e" % worst)
assert worst < 1e-8
