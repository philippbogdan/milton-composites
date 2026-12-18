"""Adversarial search: laminates (trees) of fraction exactly 1 - b with the smallest score B.

The claim under attack: for 1/3 < t < 1/2 and every delta > 0 there is b_0 such that every laminate with
sigma fraction 1 - b, 0 < b < b_0, has B >= L - delta, L = (3t-1)(1-2t).

A tree topology is fixed per run, its parameters are, for every fork, a raw normal (3 numbers, normalised)
and a logit z of the share of its first child, the fraction is made exactly 1 - b by one more top layer
with a pure phase (normal: 3 more parameters), which loses no laminate. B is computed from the readings
tr K/3 at sigma = 1 + 1/b and 1 + 2/b, by the lamination formula, vectorised over a CMA-ES population.
The best trees are polished by Nelder-Mead and re-evaluated in 50-digit mpmath arithmetic.

C7(i) and C7(ii) are the names in these files of the two laminates built by c7_tree in items.py.
Phase 1 runs CMA-ES from many seeds (the sharp example C7(i), C7(ii), tilted, enriched and oblique versions,
random multi-state trees, sequential laminates, random trees), phase 2 moves the best trees of each b to the
other b, phase 3 grows deeper trees from the best ones, to see whether depth helps.

usage: search.py OUTDIR [minutes_per_case] [workers]
"""
import json
import math
import os
import random
import sys
import time
from multiprocessing import Pool

import cma
import mpmath as mp
import numpy as np
from scipy.optimize import minimize

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
from gmpy2 import mpq  # noqa: E402

import lam  # noqa: E402

BS = [1e-2, 1e-3, 1e-4]
TS = [0.36, 0.40, 0.45]


def Lof(t):
    return (3 * t - 1) * (1 - 2 * t)

# ------------------------------------------------------------------ topologies


def tree_to_spec(T):
    """Post-order node list and the parameter vector reproducing the tree T (floats)."""
    nodes, x = [], []

    def walk(S):
        if lam.is_leaf(S):
            nodes.append(("L", int(S)))
            return len(nodes) - 1
        n, th, A, B = S
        i1, i2 = walk(A), walk(B)
        th = min(max(float(th), 1e-300), 1 - 1e-16)
        x.extend([float(v) for v in n] + [math.log(th) - math.log1p(-th)])
        nodes.append(("F", i1, i2, len(x) // 4 - 1))
        return len(nodes) - 1
    walk(T)
    x.extend([0.0, 0.0, 1.0])            # normal of the fixing layer
    return nodes, np.array(x)


def spec_to_tree(nodes, x, num=float):
    """The tree (without its fixing layer) of a parameter vector, in floats or mpmath numbers."""
    built = []
    for nd in nodes:
        if nd[0] == "L":
            built.append(nd[1])
        else:
            j = nd[3]
            n = [num(v) for v in x[4 * j:4 * j + 3]]
            r = sum(v * v for v in n) ** 0.5 if num is float else mp.sqrt(sum(v * v for v in n))
            z = num(x[4 * j + 3])
            th = 1 / (1 + (math.exp(-z) if num is float else mp.exp(-z)))
            built.append((tuple(v / r for v in n), th, built[nd[1]], built[nd[2]]))
    return built[-1]


def with_fix(T, x, b, num=float):
    n = [num(v) for v in x[-3:]]
    r = sum(v * v for v in n) ** 0.5 if num is float else mp.sqrt(sum(v * v for v in n))
    return lam.fix_fraction(T, num(b), tuple(v / r for v in n))

# ------------------------------------------------------------------ vectorised score


def lam_np(K1, K2, n, th, om):
    """Lamination formula on stacks: K* (..., 2, 3, 3), n (P, 3), th = share of K1, om = 1 - th (P,)."""
    nn = n[:, None, :, None]
    K1n = (K1 @ nn)[..., 0]
    K2n = (K2 @ nn)[..., 0]
    n2 = n[:, None, :]
    den = om[:, None] * (n2 * K1n).sum(-1) + th[:, None] * (n2 * K2n).sum(-1)
    Dn = K1n - K2n
    c = (th * om)[:, None] / den
    return th[:, None, None, None] * K1 + om[:, None, None, None] * K2 - c[..., None, None] * Dn[..., :, None] * Dn[..., None, :]


def evaluate(nodes, X, b, t):
    P = X.shape[0]
    sig = np.array([1 + 1 / b, 1 + 2 / b])
    I = np.eye(3)
    K, fr = [], []
    for nd in nodes:
        if nd[0] == "L":
            v = sig if nd[1] == 1 else np.ones(2)
            K.append(np.broadcast_to(v[None, :, None, None] * I, (1, 2, 3, 3)))
            fr.append(np.full(P, float(nd[1])))
        else:
            j = nd[3]
            n = X[:, 4 * j:4 * j + 3]
            n = n / np.linalg.norm(n, axis=1, keepdims=True)
            z = np.clip(X[:, 4 * j + 3], -700, 700)
            th, om = 1 / (1 + np.exp(-z)), 1 / (1 + np.exp(z))
            K.append(lam_np(K[nd[1]], K[nd[2]], n, th, om))
            fr.append(th * fr[nd[1]] + om * fr[nd[2]])
    fT, KT = fr[-1], K[-1]
    target = 1 - b
    add_sig = fT < target
    s = np.where(add_sig, (target - fT) / np.where(add_sig, 1 - fT, 1), 1 - target / np.where(add_sig, 1, fT))
    s = np.clip(s, 0, 1)
    n0 = X[:, -3:] / np.linalg.norm(X[:, -3:], axis=1, keepdims=True)
    Kp = np.where(add_sig[:, None, None, None], (sig[None, :, None, None] * I), np.broadcast_to(I, (1, 2, 3, 3)))
    Kr = lam_np(Kp, KT, n0, s, 1 - s)
    r = np.trace(Kr, axis1=2, axis2=3) / 3
    f = 1 - b
    M1 = b * (r[:, 0] - 1) / f
    M2 = b * (r[:, 1] - 1) / (2 * f)
    B = (1 - 6 * (1 + t) ** 2 * (1 - M1) + 1.5 * (1 + 2 * t) ** 2 * (1 - M2)) / b
    B = np.where(np.isfinite(B), B, 1e12)
    return B


def B_mp(nodes, x, b, t, dps=50):
    """The score of the parameter vector in mpmath (dps digits), fraction exactly 1 - b."""
    with mp.workdps(dps):
        T = with_fix(spec_to_tree(nodes, x, mp.mpf), x, mp.mpf(b), mp.mpf)
        bb = mp.mpf(b)
        f = lam.volume_fraction(T)
        B = lam.score_B(lam.reading(T, 1 + 1 / bb), lam.reading(T, 1 + 2 / bb), bb, mp.mpf(t))
        return B, abs(f - (1 - bb))

# ------------------------------------------------------------------ seeds


def float_tree(T):
    if lam.is_leaf(T):
        return T
    n, th, A, B = T
    return (tuple(float(v) for v in n), float(th), float_tree(A), float_tree(B))


def runit(rng):
    v = np.array([rng.gauss(0, 1) for _ in range(3)])
    return tuple(v / np.linalg.norm(v))


def c7(case, b, t):
    import items
    tq = mpq(round(t * 100), 100)
    bq = mpq(1, round(1 / b))
    q = (3 - 1 / tq) / 6
    return float_tree(items.c7_tree(case, bq, tq, q))


def chain(rng, b, t, m, phases=None, base=1):
    """A state: a pure phase (base), then m layers of pure phases (unit by default) with shares about b t."""
    T = base
    for k in range(m):
        ph = 0 if phases is None else phases[k]
        th = b * t * rng.uniform(0.3, 3) if ph != base else rng.uniform(0.05, 0.5)
        T = (runit(rng) if rng.random() < 0.5 else tuple(np.eye(3)[rng.randrange(3)]), th, ph, T)
    return T


def outer(rng, states):
    """A random binary tree over the given states, random normals and shares."""
    items_ = list(states)
    while len(items_) > 1:
        i, j = sorted(rng.sample(range(len(items_)), 2))
        A, B = items_[i], items_[j]
        new = (runit(rng), rng.uniform(0.1, 0.9), A, B)
        items_ = [s for k, s in enumerate(items_) if k not in (i, j)] + [new]
    return items_[0]


def enrich(rng, T, k):
    """Insert k pure-phase layers of share 1e-6 at random places: the same B to start, more freedom."""
    for _ in range(k):
        paths = []

        def collect(S, path):
            paths.append(path)
            if not lam.is_leaf(S):
                collect(S[2], path + (2,)); collect(S[3], path + (3,))
        collect(T, ())
        path = rng.choice(paths)

        def rebuild(S, p):
            if not p:
                return (runit(rng), 1e-6, rng.choice((0, 1)), S)
            S = list(S)
            S[p[0]] = rebuild(S[p[0]], p[1:])
            return tuple(S)
        T = rebuild(T, path)
    return T


def oblique(rng, T, scale):
    """Tilt every normal by a random amount of the given size."""
    if lam.is_leaf(T):
        return T
    n, th, A, B = T
    v = np.array(n) + scale * np.array([rng.gauss(0, 1) for _ in range(3)])
    return (tuple(v / np.linalg.norm(v)), th, oblique(rng, A, scale), oblique(rng, B, scale))


def seeds(b, t, rng):
    out = []
    s1, s2 = c7("i", b, t), c7("ii", b, t)
    out.append(("C7(i) exact", s1, 0.2))
    out.append(("C7(ii) exact", s2, 0.2))
    for k in range(4):
        out.append((f"C7(i) tilted {k}", oblique(rng, s1, 0.3), 0.3))
    for k in range(4):
        out.append((f"C7(i) enriched {k}", enrich(rng, s1, rng.randint(2, 5)), 0.5))
    for k in range(2):
        out.append((f"C7(ii) enriched {k}", enrich(rng, s2, rng.randint(2, 5)), 0.5))
    for k in range(3):
        out.append((f"C7(i) oblique normals {k}", oblique(rng, s1, 5.0), 0.5))
    for k in range(6):   # several states made of thin layers, random outer trees, oblique normals
        ns = rng.randint(2, 5)
        sts = [chain(rng, b, t, rng.randint(1, 4)) for _ in range(ns)]
        out.append((f"states {ns} random {k}", outer(rng, sts), 0.8))
    for k in range(3):   # states with layers of both phases
        ns = rng.randint(2, 4)
        sts = [chain(rng, b, t, rng.randint(2, 5), [rng.choice((0, 1, 0)) for _ in range(6)]) for _ in range(ns)]
        out.append((f"mixed states {ns} random {k}", outer(rng, sts), 0.8))
    for k in range(3):   # sequential laminates
        m = rng.randint(3, 8)
        out.append((f"chain {m} random {k}", chain(rng, b, t, m), 0.8))
    for k in range(4):   # tilted and enriched together
        out.append((f"C7(i) tilted+enriched {k}", enrich(rng, oblique(rng, s1, 0.3), rng.randint(1, 4)), 0.3))
    for k in range(3):   # deeper states: chains of 4 to 6 thin unit layers, oblique
        ns = rng.randint(2, 3)
        sts = [chain(rng, b, t, rng.randint(4, 6)) for _ in range(ns)]
        out.append((f"deep states {ns} random {k}", outer(rng, sts), 0.5))
    for k in range(3):   # random full trees
        T = lam.random_tree(rng, rng.randint(3, 5), exact=False, leaf_prob=0.3)
        out.append((f"random tree {k}", T, 1.0))
    return out

# ------------------------------------------------------------------ optimisation


def cma_run(nodes, x0, sigma0, b, t, budget, seed):
    n = len(x0)
    opts = {"seed": seed, "verbose": -9, "maxfevals": budget, "popsize": max(16, 4 + int(3 * math.log(n)) * 2),
            "tolfun": 1e-14, "tolx": 1e-13, "tolstagnation": 2000}
    es = cma.CMAEvolutionStrategy(x0, sigma0, opts)
    while not es.stop():
        X = np.array(es.ask())
        es.tell(list(X), evaluate(nodes, X, b, t).tolist())
    return np.array(es.result.xbest), float(es.result.fbest), es.result.evaluations


def value_and_grad(nodes, x, b, t, h=1e-6):
    """B and its gradient by central differences, all 2n + 1 points in one vectorised batch."""
    n = len(x)
    X = np.repeat(x[None, :], 2 * n + 1, axis=0)
    idx = np.arange(n)
    X[1 + idx, idx] += h
    X[1 + n + idx, idx] -= h
    v = evaluate(nodes, X, b, t)
    return float(v[0]), (v[1:n + 1] - v[n + 1:]) / (2 * h)


def polish(nodes, x, b, t, rounds=3):
    """L-BFGS with batched finite-difference gradients, then Nelder-Mead, then L-BFGS again."""
    fun = lambda y: float(evaluate(nodes, y[None, :], b, t)[0])
    best = (fun(x), x)
    for _ in range(rounds):
        r = minimize(value_and_grad, best[1], args=(b, t), jac=True, method="L-BFGS-B",
                     options={"maxiter": 3000, "ftol": 1e-16, "gtol": 1e-12}) if False else             minimize(lambda y: value_and_grad(nodes, y, b, t), best[1], jac=True, method="L-BFGS-B",
                     options={"maxiter": 3000, "ftol": 1e-16, "gtol": 1e-11})
        if r.fun < best[0]:
            best = (float(r.fun), r.x)
        r = minimize(fun, best[1], method="Nelder-Mead",
                     options={"maxfev": 6000, "xatol": 1e-12, "fatol": 1e-16, "adaptive": True})
        if r.fun < best[0] - 1e-15:
            best = (float(r.fun), r.x)
        else:
            break
    return best[1], best[0]


def describe(T, ind=0):
    if lam.is_leaf(T):
        return " " * ind + ("sigma" if T == 1 else "unit")
    n, th, A, B = T
    return (" " * ind + f"fork n=({float(n[0]):+.4f},{float(n[1]):+.4f},{float(n[2]):+.4f}) share {float(th):.6g}\n"
            + describe(A, ind + 2) + "\n" + describe(B, ind + 2))


def run_case(args):
    b, t, minutes, outdir = args
    rng = random.Random(f"search:{b}:{t}")
    t_end = time.time() + 60 * minutes
    L = Lof(t)
    log = []
    sd = seeds(b, t, rng)
    k = 0
    evals = 0
    # one pass over all seeds, then restarts with other step sizes from the best runs while time remains
    queue = [(name, tree_to_spec(T), s0, 4000) for name, T, s0 in sd]
    results = []
    while time.time() < t_end:
        if not queue:
            results.sort(key=lambda r: r[0])
            for B0, name, nodes, x in results[:4]:
                queue.append((name.split(" restart")[0] + " restart", (nodes, x), rng.choice((0.05, 0.3, 1.0, 2.0)), 20000))
        name, (nodes, x0), s0, budget = queue.pop(0)
        B_start = float(evaluate(nodes, x0[None, :], b, t)[0])
        x, Bv, ne = cma_run(nodes, x0, s0, b, t, budget, 1000 + k)
        if B_start < Bv:
            x, Bv = x0, B_start
        x, Bv = polish(nodes, x, b, t, rounds=1)
        evals += ne
        k += 1
        results.append((Bv, name, nodes, x))
        log.append({"seed": name, "B_start": B_start, "B_best": Bv, "evals": ne})
    # polish the five best runs, verify in mpmath
    results.sort(key=lambda r: r[0])
    final = []
    for Bv, name, nodes, x in results[:5]:
        xp, Bp = polish(nodes, x, b, t, rounds=4)
        Bm, fe = B_mp(nodes, xp, b, t)
        final.append({"seed": name, "B_cma": Bv, "B_polished": Bp, "B_mp50": float(Bm), "fraction_error_mp": float(fe),
                      "tree": describe(with_fix(spec_to_tree(nodes, xp), xp, b)), "x": xp.tolist(),
                      "nodes": [list(nd) for nd in nodes]})
    final.sort(key=lambda r: r["B_mp50"])
    # the exact sharp example at this (b, t), for reference
    n7, x7 = tree_to_spec(c7("i", b, t))
    B7 = float(B_mp(n7, x7, b, t)[0])
    # the best run from each kind of seed
    kinds = {}
    for e in log:
        kind = e["seed"].split(" restart")[0].rstrip("0123456789 ")
        kinds[kind] = min(kinds.get(kind, np.inf), e["B_best"])
    out = {"b": b, "t": t, "L": L, "B_C7i": B7, "best": final[0], "top5": final, "best_by_kind": kinds,
           "runs": log, "evals": evals}
    with open(os.path.join(outdir, f"case_b{b:g}_t{t:g}.json"), "w") as fh:
        json.dump(out, fh, indent=1)
    return (b, t, L, B7, final[0]["B_mp50"], final[0]["seed"], evals, len(log))


def transfer_case(args):
    """Phase 2: the best trees found at every b for this t, moved to the target b (thin shares scaled by
    b_target/b_source), then CMA-ES with small steps and the polish."""
    b, t, outdir = args
    found = []
    for bs in BS:
        with open(os.path.join(outdir, f"case_b{bs:g}_t{t:g}.json")) as fh:
            d = json.load(fh)
        for e in d["top5"]:
            found.append((bs, e))
    with open(os.path.join(outdir, f"case_b{b:g}_t{t:g}.json")) as fh:
        mine = json.load(fh)
    out = []
    for k, (bs, e) in enumerate(found):
        nodes = [tuple(nd) for nd in e["nodes"]]
        x = np.array(e["x"])
        if bs != b:
            z = x[3:-3:4].copy() if False else None
            for j in range((len(x) - 3) // 4):
                zj = x[4 * j + 3]
                if zj < math.log(0.05 / 0.95):
                    x[4 * j + 3] = zj + math.log(b / bs)
                elif zj > math.log(0.95 / 0.05):
                    x[4 * j + 3] = zj - math.log(b / bs)
        Bv0 = float(evaluate(nodes, x[None, :], b, t)[0])
        xb, Bv, _ = cma_run(nodes, x, 0.05, b, t, 8000, 5000 + k)
        if Bv0 < Bv:
            xb, Bv = x, Bv0
        xb, Bv = polish(nodes, xb, b, t, rounds=3)
        Bm, fe = B_mp(nodes, xb, b, t)
        out.append({"seed": f"from b={bs:g}: {e['seed']}", "B_polished": Bv, "B_mp50": float(Bm), "fraction_error_mp": float(fe),
                    "tree": describe(with_fix(spec_to_tree(nodes, xb), xb, b)), "x": xb.tolist(),
                    "nodes": [list(nd) for nd in nodes]})
    out.sort(key=lambda r: r["B_mp50"])
    mine["transfer"] = out
    if out[0]["B_mp50"] < mine["best"]["B_mp50"]:
        mine["best"] = out[0]
    with open(os.path.join(outdir, f"case_b{b:g}_t{t:g}.json"), "w") as fh:
        json.dump(mine, fh, indent=1)
    return b, t, mine["L"], mine["B_C7i"], mine["best"]["B_mp50"], mine["best"]["seed"]


def write_summary(outdir):
    summary = []
    for b in BS:
        for t in TS:
            with open(os.path.join(outdir, f"case_b{b:g}_t{t:g}.json")) as fh:
                d = json.load(fh)
            nf = sum(1 for nd in d["best"]["nodes"] if nd[0] == "F") + 1
            summary.append((b, t, d["L"], d["B_C7i"], d["best"]["B_mp50"], d["best"]["seed"], nf))
    summary.sort(key=lambda r: (r[1], -r[0]))
    print("result: smallest B found, against L (an O(b) trend shows as (L-B)/b steady, an O(sqrt b) one as (L-B)/sqrt(b) steady)")
    for b, t, L, B7, Bmin, name, nf in summary:
        print(f"  t={t:g} b={b:g}: L={L:.6f}  C7(i) exact B={B7:.6f}  smallest B={Bmin:.6f}  L-B={L - Bmin:+.3e}  "
              f"(L-B)/b={(L - Bmin) / b:.3f}  (L-B)/sqrt(b)={(L - Bmin) / math.sqrt(b):.4f}  {nf} forks, from '{name}'", flush=True)
    with open(os.path.join(outdir, "summary.json"), "w") as fh:
        json.dump([dict(zip(("b", "t", "L", "B_C7i", "B_min", "seed", "forks"), r)) for r in summary], fh, indent=1)


def n_forks(T):
    return 0 if lam.is_leaf(T) else 1 + n_forks(T[2]) + n_forks(T[3])


def deepen_once(rng, T, b):
    """One random way to make the tree deeper without changing it much: a thin pure-phase layer whose
    normal is a tilt of an existing normal, or a new thin state, at a random place."""
    normals = []

    def col(S):
        if not lam.is_leaf(S):
            normals.append(S[0]); col(S[2]); col(S[3])
    col(T)
    paths = []

    def collect(S, path):
        paths.append(path)
        if not lam.is_leaf(S):
            collect(S[2], path + (2,)); collect(S[3], path + (3,))
    collect(T, ())
    path = rng.choice(paths)
    kind = rng.random()
    if kind < 0.6:
        v = np.array(rng.choice(normals)) + rng.choice((0.01, 0.05, 0.2)) * np.array([rng.gauss(0, 1) for _ in range(3)])
        new = lambda S: (tuple(v / np.linalg.norm(v)), b * rng.uniform(0.02, 0.5), 0 if rng.random() < 0.8 else 1, S)
    else:
        st = chain(rng, b, 0.4, rng.randint(1, 3))
        new = lambda S: (runit(rng), rng.uniform(0.02, 0.3), st, S)

    def rebuild(S, p):
        if not p:
            return new(S)
        S = list(S)
        S[p[0]] = rebuild(S[p[0]], p[1:])
        return tuple(S)
    return rebuild(T, path)


def deepen_case(args):
    """Phase 3: does depth help? Repeatedly deepen the best trees and optimise again, keep the best at each size."""
    b, t, minutes, outdir = args
    rng = random.Random(f"deepen:{b}:{t}")
    with open(os.path.join(outdir, f"case_b{b:g}_t{t:g}.json")) as fh:
        mine = json.load(fh)
    e = mine["best"]
    nodes = [tuple(nd) for nd in e["nodes"]]
    T0 = with_fix(spec_to_tree(nodes, np.array(e["x"])), np.array(e["x"]), b)
    pool = [(e["B_mp50"], T0)]
    by_size = {n_forks(T0): e["B_mp50"]}
    t_end = time.time() + 60 * minutes
    k = 0
    while time.time() < t_end:
        pool.sort(key=lambda r: r[0])
        base = pool[min(int(rng.expovariate(1.0)), len(pool) - 1)][1]
        T = base
        for _ in range(rng.randint(1, 3)):
            T = deepen_once(rng, T, b)
        nodes, x = tree_to_spec(T)
        xb, Bv, _ = cma_run(nodes, x, rng.choice((0.02, 0.1, 0.3)), b, t, 6000, 9000 + k)
        x0v = float(evaluate(nodes, x[None, :], b, t)[0])
        if x0v < Bv:
            xb, Bv = x, x0v
        xb, Bv = polish(nodes, xb, b, t, rounds=2)
        k += 1
        Tn = with_fix(spec_to_tree(nodes, xb), xb, b)
        size = n_forks(Tn)
        by_size[size] = min(by_size.get(size, np.inf), Bv)
        pool.append((Bv, Tn))
        pool = sorted(pool, key=lambda r: r[0])[:12]
    Bbest, Tbest = min(pool, key=lambda r: r[0])
    nodes, x = tree_to_spec(Tbest)
    Bm, fe = B_mp(nodes, x, b, t)
    mine["deepen"] = {"tries": k, "B_min_by_forks": {str(s): v for s, v in sorted(by_size.items())},
                      "best": {"B_mp50": float(Bm), "fraction_error_mp": float(fe), "tree": describe(with_fix(Tbest, x, b) if False else Tbest),
                               "x": x.tolist(), "nodes": [list(nd) for nd in nodes]}}
    if float(Bm) < mine["best"]["B_mp50"]:
        mine["best"] = dict(mine["deepen"]["best"], seed="deepened " + mine["best"]["seed"])
    with open(os.path.join(outdir, f"case_b{b:g}_t{t:g}.json"), "w") as fh:
        json.dump(mine, fh, indent=1)
    return b, t, k, by_size, float(Bm)


if __name__ == "__main__":
    outdir = sys.argv[1]
    minutes = float(sys.argv[2]) if len(sys.argv) > 2 else 6
    workers = int(sys.argv[3]) if len(sys.argv) > 3 else 5
    os.makedirs(outdir, exist_ok=True)
    if len(sys.argv) > 4 and sys.argv[4] == "deepen":       # more of phase 3 only, from the current bests
        print(f"phase 3 again: deeper trees, {minutes:g} minutes per case", flush=True)
        with Pool(workers) as pool:
            for b, t, k, by_size, Bm in pool.imap_unordered(deepen_case, [(b, t, minutes, outdir) for b in BS for t in TS]):
                sizes = ", ".join(f"{s}:{v:.6f}" for s, v in sorted(by_size.items()))
                print(f"  b={b:g} t={t:g}: {k} tries, smallest B by number of forks {{{sizes}}}", flush=True)
        write_summary(outdir)
        sys.exit(0)
    cases = [(b, t, minutes, outdir) for b in BS for t in TS]
    print("phase 1: search from every seed", flush=True)
    with Pool(workers) as pool:
        for res in pool.imap_unordered(run_case, cases):
            b, t, L, B7, Bmin, name, ev, nr = res
            print(f"  b={b:g} t={t:g}: L={L:.6f}  C7(i) B={B7:.6f}  smallest B={Bmin:.6f}  "
                  f"(L-B)/b={(L - Bmin) / b:.4f}  from '{name}'  [{nr} runs, {ev} CMA evaluations]", flush=True)
    print("phase 2: the best trees of every b moved to the other b and optimised again", flush=True)
    with Pool(workers) as pool:
        for res in pool.imap_unordered(transfer_case, [(b, t, outdir) for b in BS for t in TS]):
            print(f"  b={res[0]:g} t={res[1]:g}: smallest B={res[4]:.6f}", flush=True)
    print("phase 3: deeper trees grown from the best ones", flush=True)
    with Pool(workers) as pool:
        for b, t, k, by_size, Bm in pool.imap_unordered(deepen_case, [(b, t, minutes * 0.75, outdir) for b in BS for t in TS]):
            sizes = ", ".join(f"{s}:{v:.6f}" for s, v in sorted(by_size.items()))
            print(f"  b={b:g} t={t:g}: {k} tries, smallest B by number of forks {{{sizes}}}", flush=True)
    write_summary(outdir)
