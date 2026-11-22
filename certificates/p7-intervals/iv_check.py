# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy", "python-flint==0.9.0"]
# ///
"""Check the inequalities of the interval theorem (INTERVAL_SOLIDS.md) for one parameter interval, from the node
records of iv_node.py.  All arithmetic is exact (rationals), except cos, acos and pi, which are enclosed with Arb
and replaced by rational bounds on the safe side.

Notation.  sigma in [-1, 1] is the normalised parameter, p(sigma) = sum_k c_k T_k(sigma) the polynomial family,
q_j the node profiles (p(sigma_j) rounded to the grid), G the map (mean of x^2, Re W), t(sigma) its affine target,
A(sigma) = sum_k A_k sigma^k the prescribed approximate inverse.  E is the closed ellipse with foci -1, 1 and sum of
semi-axes kappa.

What is checked, in this order:
  (T) every p(sigma), sigma in E, lies within rho_t < rho_0 (shape norm) of some node profile;
  (M) hence |G(p(sigma))| <= M and |DG(p(sigma))| <= M / (rho_0 - rho_t) on E, with M the largest crude bound of the nodes;
  (R) eps >= sup over [-1,1] of |G(p(sigma)) - t(sigma)|, from the node residuals: the Chebyshev truncation of degree n
      of this analytic function differs from it by at most E_n = 2 (M + |t|_E) kappa^-n / (kappa - 1), and a polynomial of
      degree n is at most max over the nodes / cos(n dtheta), where dtheta is the largest distance of an angle from the
      nearest node angle (Szego's inequality);
  (D) d >= sup over [-1,1] of |I - DG(p(sigma)) A(sigma)|, in the same way from the node defects;
  (H) a bound H for the second derivative of G on the balls of radius rho_H / 5 about the node profiles;
  (C) the contraction: c = d + H K^2 beta < 1 and eps <= (1 - c) beta, with K >= |A(sigma)| on [-1,1];
  (G) every exact profile is positive and stays inside the cell.

usage: iv_check.py spec.json PREFIX INVERSE.json [KAPPA [RHO0_DEN [RHOH_DEN]]]      (records PREFIX%03d.json)"""
import sys, json
from fractions import Fraction as F
from flint import arb, ctx

import os
import quarter_kernel as qk
import iv_family

ctx.prec = 300
spec = json.load(open(sys.argv[1]))
prefix = sys.argv[2]
inv = json.load(open(sys.argv[3]))
NPZ = sys.argv[3].replace(".json", ".npz")                 # the polynomial inverse itself
KAPPA = F(sys.argv[4]) if len(sys.argv) > 4 else None
RHO0 = F(1, int(sys.argv[5])) if len(sys.argv) > 5 else None
RHOH = F(1, int(sys.argv[6])) if len(sys.argv) > 6 else None
fam = spec["family"]
S_C, HW = F(fam["s_c"]), F(fam["h"])
F0, F1, R0, R1 = [F(v) for v in fam["path"]]
B = F(spec["b"])
cheb = [[F(v) for v in row] for row in fam["cheb"]]
MODES = fam["modes"]
nodes = spec["nodes"]
N = len(nodes)
recs = [json.load(open(prefix % j)) for j in range(N)]
bad = [j for j, r in enumerate(recs) if not r.get("done")]
if bad:
    print("NOT CERTIFIED: nodes without a record:", bad[:20], recs[bad[0]].get("failed"))
    sys.exit(1)


def lower(x):
    m, e = x.lower().man_exp()
    return F(int(m)) * F(2) ** int(e)


def upper(x):
    m, e = x.upper().man_exp()
    return F(int(m)) * F(2) ** int(e)


def afrac(x):
    return arb(x.numerator) / x.denominator


W = [F(qk.weight(4 * j, False), qk.WEIGHT_UNIT) for j in range(MODES + 1)]       # >= sigma^(4j)
xnorm = lambda v: sum((1 + 4 * j) * W[j] * abs(c) for j, c in enumerate(v))


def family(sigma):
    out = []
    n = len(cheb) - 1
    for j in range(MODES + 1):
        b1 = b2 = F(0)
        for k in range(n, 0, -1):
            b1, b2 = 2 * sigma * b1 - b2 + cheb[k][j], b1
        out.append(sigma * b1 - b2 + cheb[0][j])
    return out


cn = [xnorm(row) for row in cheb]
sig = [F(nd["sigma"]) for nd in nodes]
# rounding of the node profiles and consistency of the records with the family
assert HW > 0
# the inverse: its coefficient norms are recomputed from the file, and every record must have used this very file
HIGH_MODE = int(spec.get("settings", {}).get("HIGH_MODE", 1024))
norms_npz = iv_family.inverse_norms_1d(NPZ, HIGH_MODE)
npz_sha = iv_family.file_sha(NPZ)
npz_time = os.path.getmtime(NPZ)
tau3 = F(0)
tied = dict(profile_hash=0, mean_square_only=0, inverse_hash=0, inverse_name_and_time=0)
for j, nd in enumerate(nodes):
    q = [F(v) for v in nd["coeffs"]]
    pj = family(sig[j])
    assert len(pj) == len(q) == MODES + 1, "node %d: profile length" % j
    tau3 = max(tau3, xnorm([a - b for a, b in zip(pj, q)]))
    s = S_C + HW * sig[j]
    assert F(nd["s"]) == s and F(nd["area"]) == 4 * B * (F0 + F1 * s) and F(nd["ratio"]) == R0 + R1 * s
    r = recs[j]
    assert r["s"] == nd["s"] and r["area"] == nd["area"] and r["ratio"] == nd["ratio"] and r["b"] == spec["b"], "node %d: parameters" % j
    assert r["strip"] == spec["strip"] and r["settings"] == spec.get("settings", {}) and r["modes"] == MODES, "node %d: settings" % j
    # the record was computed for this very profile: its exact mean square, and its fingerprint where recorded
    assert F(r["mean_square"]) == q[0] ** 2 + sum(c * c for c in q[1:]) / 2, "node %d: mean square of the profile" % j
    if "profile_sha" in r:
        assert r["profile_sha"] == iv_family.profile_sha(q), "node %d: profile fingerprint" % j
        tied["profile_hash"] += 1
    else:
        tied["mean_square_only"] += 1
    # ... and with this very inverse (never with the node's own proposal)
    assert r.get("inverse_file") == os.path.basename(NPZ), "node %d: was not computed with the prescribed inverse" % j
    if "inverse_sha" in r:
        assert r["inverse_sha"] == npz_sha, "node %d: inverse fingerprint" % j
        tied["inverse_hash"] += 1
    else:
        assert os.path.getmtime(prefix % j) >= npz_time, "node %d: record older than the inverse file" % j
        tied["inverse_name_and_time"] += 1
# the largest distance of an angle in [0, pi] from the nearest node angle
theta = sorted(afrac(s).acos() for s in sig)
pi = arb.pi()
gaps = [theta[0], pi - theta[-1]] + [(theta[i + 1] - theta[i]) / 2 for i in range(N - 1)]
dtheta = max(upper(g) for g in gaps)
tau2 = sum(k * cn[k] for k in range(1, len(cn))) * dtheta
rep = dict(interval=[str(S_C - HW), str(S_C + HW)], nodes=N, dtheta=float(dtheta), tau2=float(tau2), tau3=float(tau3), tied=tied)


def attempt(kappa, rho0, rhoh):
    out = dict(kappa=str(kappa), rho0=str(rho0), rhoh=str(rhoh))
    # (T)
    tau1 = sum(cn[k] * (kappa ** k - 1) for k in range(1, len(cn)))
    rho_t = tau1 + tau2 + tau3
    out.update(tau1=float(tau1), rho_t=float(rho_t))
    if not rho_t < rho0:
        return out, "tube leaves the ball"
    # (M)
    def m0(rec, rho):
        for b in rec["balls"]:
            if F(b["radius"]) == rho:
                return F(b["m0"])
        return None
    ms = [m0(r, rho0) for r in recs]
    if any(m is None for m in ms):
        return out, "a node has no crude bound for this ball"
    M = max(ms)
    L1 = M / (rho0 - rho_t)                               # |DG| on the tube
    H1 = 4 * M / (rho0 - rho_t) ** 2                      # |D^2 G| on the tube
    a_k = (kappa + 1 / kappa) / 2
    T_E = 4 * B * (abs(F0 + F1 * S_C) + abs(F1) * HW * a_k) + abs(R0 + R1 * S_C) + abs(R1) * HW * a_k
    M_res = M + T_E
    # (R) and (D)
    res_nodes = max(F(r["residual"]) for r in recs) + L1 * tau3
    anorm = norms_npz
    K_E = sum(a * a_k ** k for k, a in enumerate(anorm))
    K = sum(anorm)
    M_def = 1 + K_E * L1
    def_nodes = max(F(r["linear_defect"]) for r in recs) + K_E * H1 * tau3
    best_eps = best_d = None
    n = 1
    half_pi = lower(pi / 2)
    while n * dtheta < half_pi:
        cosl = lower((afrac(n * dtheta)).cos())
        if cosl > 0:
            tail = 2 * kappa ** (-n) / (kappa - 1)
            e = (res_nodes + M_res * tail) / cosl + M_res * tail
            d = (def_nodes + M_def * tail) / cosl + M_def * tail
            if best_eps is None or e < best_eps[0]:
                best_eps = (e, n)
            if best_d is None or d < best_d[0]:
                best_d = (d, n)
        n += 1
    eps, n_eps = best_eps
    d, n_d = best_d
    out.update(M=float(M), residual_nodes=float(res_nodes), defect_nodes=float(def_nodes), eps=float(eps), n_eps=n_eps, d=float(d), n_d=n_d,
               K=float(K), K_E=float(K_E))
    if not d < 1:
        return out, "defect bound >= 1"
    # (H)
    mh = [m0(r, rhoh) for r in recs]
    if any(m is None for m in mh):
        return out, "a node has no crude bound for the Hessian ball"
    Hs = max(mh) * (F(5, 2) / rhoh) ** 2
    # (C)
    beta = (1 - d) / (2 * Hs * K * K)
    beta = F(int(beta * 10 ** 40), 10 ** 40)
    c = d + Hs * K * K * beta
    out.update(hessian=float(Hs), beta=float(beta), contraction=float(c), slack=float((1 - c) * beta - eps))
    if not (c < 1 and eps <= (1 - c) * beta):
        return out, "residual too large for the ball"
    if not tau2 + tau3 + K * beta <= rhoh / 5:
        return out, "ball leaves the domain of the Hessian bound"
    # (G)
    dist = K * eps / (1 - c)
    pad = tau2 + tau3 + dist
    xmin = min(F(r["x_min"]) for r in recs) - pad
    xmax = max(F(r["x_max"]) for r in recs) + pad
    delta_up = max(F(r["delta_upper"]) for r in recs)
    out.update(distance=float(dist), x_min=float(xmin), x_max=float(xmax), r_max=float(delta_up * xmax))
    if not (xmin > 0 and 2 * delta_up * xmax < 1):
        return out, "the solids do not stay inside the cell"
    return out, None


kappas = [KAPPA] if KAPPA else [F(k, 100) for k in range(104, 200, 2)]
rho0s = [RHO0] if RHO0 else sorted({F(b["radius"]) for b in recs[0]["balls"]}, reverse=True)
rhohs = [RHOH] if RHOH else [F(1, 20), F(1, 16), F(1, 40), F(1, 12)]
best = None
why = {}
for rho0 in rho0s:
    for kappa in kappas:
        for rhoh in rhohs:
            out, err = attempt(kappa, rho0, rhoh)
            if err is None:
                if best is None or out["slack"] / out["beta"] > best["slack"] / best["beta"]:
                    best = out
            else:
                why[err] = out
if best is None:
    rep["certified"] = False
    rep["failures"] = why
    print("NOT CERTIFIED:", json.dumps(rep, indent=1))
    sys.exit(1)
rep.update(best)
rep["certified"] = True
rep["f_interval"] = [float(F0 + F1 * (S_C - HW)), float(F0 + F1 * (S_C + HW))]
rep["r_interval"] = [float(R0 + R1 * (S_C - HW)), float(R0 + R1 * (S_C + HW))]
rep["seconds"] = sum(r.get("seconds", 0) for r in recs)
print("CERTIFIED on s in [%s, %s]:" % tuple(rep["interval"]), json.dumps(rep))
json.dump(rep, open(prefix.replace("%03d.json", "") + "_certificate.json", "w"), indent=1)
