# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy", "python-flint==0.9.0"]
# ///
"""Check the inequalities of the patch theorem (INTERVAL_SOLIDS.md) for one rectangle of the plane of disk laws,
from the node records of iv_node.py.  Exact rational arithmetic, except cos, acos and pi, which are enclosed with Arb
and replaced by rational bounds on the safe side.

Notation.  s = (s1, s2) in [-1,1]^2, f = f_c + h1 s1, r = r_c + h2 s2; p(s) = sum c[k1][k2] T_k1(s1) T_k2(s2) the
polynomial family; q_J the node profiles (p at the node, rounded to the grid); G the map (mean of x^2, Re W) with
target t(s) = (4 b f, r); A(s) = sum A_k1k2 s1^k1 s2^k2 the prescribed approximate inverse.  E_i is the closed ellipse
with foci -1, 1 and sum of semi-axes kappa_i.

Checked, in this order:
  (T) every p(s), s in E_1 x E_2, lies within rho_t < rho_0 of some node profile;
  (M) hence |G(p(s))| <= M and |DG(p(s))| <= M/(rho_0 - rho_t) there, M the largest crude bound of the nodes;
  (R) eps >= sup over the square of |G(p(s)) - t(s)|: the Chebyshev truncation of degrees (n1, n2) of this analytic
      function differs from it by at most the remainder Rem, and a polynomial of degrees (n1, n2) is at most its
      largest node value divided by cos(n1 dtheta1) cos(n2 dtheta2);
  (D) d >= sup over the square of |I - DG(p(s)) A(s)|, in the same way;
  (H) a bound H for the second derivative of G near the node profiles;
  (C) the contraction: c = d + H K^2 beta < 1 and eps <= (1 - c) beta;
  (G) every exact profile is positive and stays inside the cell.

usage: iv2_check.py spec.json PREFIX INVERSE.json      (records PREFIX%05d.json)"""
import sys, json, time, gzip
from pathlib import Path
import numpy as np
from fractions import Fraction as F
from flint import arb, ctx

import os
import quarter_kernel as qk
import iv_family

ctx.prec = 300
t0 = time.time()
spec = json.load(open(sys.argv[1]))
prefix = sys.argv[2]
inv = json.load(open(sys.argv[3]))
NPZ = sys.argv[3].replace(".json", ".npz")                 # the polynomial inverse itself
VERIFY = int(sys.argv[4]) if len(sys.argv) > 4 else 1      # 1: every node is checked against the family (the only setting that certifies)
fam = spec["family2"]
F_C, H1, R_C, H2 = F(fam["f_c"]), F(fam["h1"]), F(fam["r_c"]), F(fam["h2"])
B = F(spec["b"])
MODES = fam["modes"]
g = spec["grid"]
sg1 = [F(v) for v in g["sigma1"]]; sg2 = [F(v) for v in g["sigma2"]]
n1, n2 = len(sg1), len(sg2)
compressed = prefix.endswith(".jsonl.gz")
if compressed:
    with gzip.open(prefix,"rt") as stream:
        recs=[json.loads(line) for line in stream]
    if len(recs)!=n1*n2:raise ValueError("Rectangle grid is incomplete.")
    if not all(r.get("profile_sha") and r.get("inverse_sha") for r in recs):
        raise ValueError("Compressed rectangle receipts require both original digests.")
else:
    recs=[]
    for j in range(n1*n2):
        try:
            with open(prefix % j) as stream: recs.append(json.load(stream))
        except (OSError,ValueError):
            recs.append(dict(done=False,failed="no record"))
bad=[j for j,r in enumerate(recs) if not r.get("done")]
if bad:
    print("NOT CERTIFIED: %d nodes without a record, first %s: %s" % (len(bad), bad[:10], recs[bad[0]].get("failed")))
    sys.exit(1)


def lower(x):
    m, e = x.lower().man_exp()
    return F(int(m)) * F(2) ** int(e)


def upper(x):
    m, e = x.upper().man_exp()
    return F(int(m)) * F(2) ** int(e)


def afrac(x):
    return arb(x.numerator) / x.denominator


W = [F(qk.weight(4 * j, False), qk.WEIGHT_UNIT) for j in range(MODES + 1)]
den = int(fam["cheb_den"])
cn = [[sum((1 + 4 * j) * W[j] * abs(int(v)) for j, v in enumerate(vec)) / den for vec in row] for row in fam["cheb_int"]]
m1, m2 = len(cn) - 1, len(cn[0]) - 1
# the node profile is p(node) rounded to the grid: at most half a grid step in every coefficient
tau3 = sum((1 + 4 * j) * W[j] for j in range(MODES + 1)) / (2 * iv_family.GRID)
# consistency of the records with the family: parameters, targets, and the exact mean square of the node profile
assert H1 > 0 and H2 > 0
HIGH_MODE = int(spec.get("settings", {}).get("HIGH_MODE", 1024))
norms_npz, degs_npz = iv_family.inverse_norms_2d(NPZ, HIGH_MODE)
npz_sha = iv_family.file_sha(NPZ)
npz_time = os.path.getmtime(NPZ)
tied = dict(profile_hash=0, mean_square_only=0, inverse_hash=0, inverse_name_and_time=0, not_checked=0)
family_coefficients=fam["cheb_int"]
def row_coefficients(s1):
    a=int(fam["cheb_den"])
    m=len(family_coefficients)-1
    terms,q=iv_family.cheb_integers(s1,m)
    weights=[t*q**(m-i) for i,t in enumerate(terms)]
    columns=list(zip(*family_coefficients))
    return [[sum(w*int(v) for w,v in zip(weights,coef)) for coef in zip(*col)]
            for col in columns], a*q**m

def profile_from_row(row,s2):
    columns,den=row
    m=len(columns)-1
    terms,q=iv_family.cheb_integers(s2,m)
    weights=[t*q**(m-i) for i,t in enumerate(terms)]
    den*=q**m
    return [F((2*sum(w*v for w,v in zip(weights,col))*iv_family.GRID+den)//(2*den),iv_family.GRID)
            for col in zip(*columns)]
for J in range(n1 * n2):
    j1, j2 = divmod(J, n2)
    r = recs[J]
    # cheap ties, at every node: parameters, targets, settings, and the inverse that was used
    area_t, ratio_t = iv_family.targets2(fam, B, sg1[j1], sg2[j2])
    assert F(r["area"]) == area_t and F(r["ratio"]) == ratio_t and r["b"] == spec["b"] and r["s"] == "%s,%s" % (g["sigma1"][j1], g["sigma2"][j2]), "node %d: parameters" % J
    assert r["strip"] == spec["strip"] and r["settings"] == spec.get("settings", {}) and r["modes"] == MODES, "node %d: settings" % J
    assert r.get("inverse_file") == os.path.basename(NPZ), "node %d: was not computed with the prescribed inverse" % J
    if "inverse_sha" in r:
        assert r["inverse_sha"] == npz_sha, "node %d: inverse fingerprint" % J
        tied["inverse_hash"] += 1
    else:
        assert os.path.getmtime(prefix % J) >= npz_time, "node %d: record older than the inverse file" % J
        tied["inverse_name_and_time"] += 1
    # the exact node profile, recomputed from the family
    if j2==0: current_row=row_coefficients(sg1[j1])
    if J % VERIFY:
        tied["not_checked"] += 1
        continue
    x=profile_from_row(current_row,sg2[j2])
    if j2==0:
        assert x==iv_family.rounded(iv_family.family2(fam,sg1[j1],sg2[j2]))
    assert len(x) == MODES + 1
    assert F(r["mean_square"]) == x[0] ** 2 + sum(c * c for c in x[1:]) / 2, "node %d: mean square of the profile" % J
    if "profile_sha" in r:
        assert r["profile_sha"] == iv_family.profile_sha(x), "node %d: profile fingerprint" % J
        tied["profile_hash"] += 1
    else:
        tied["mean_square_only"] += 1
pi = arb.pi()


def dtheta(sig):
    theta = sorted(afrac(s).acos() for s in sig)
    gaps = [theta[0], pi - theta[-1]] + [(theta[i + 1] - theta[i]) / 2 for i in range(len(sig) - 1)]
    return max(upper(x) for x in gaps)


dth1, dth2 = dtheta(sg1), dtheta(sg2)
tau2 = sum(cn[k1][k2] * (k1 * dth1 + k2 * dth2) for k1 in range(m1 + 1) for k2 in range(m2 + 1))
rep = dict(f_interval=[str(F_C - H1), str(F_C + H1)], r_interval=[str(R_C - H2), str(R_C + H2)], nodes=[n1, n2],
           dtheta=[float(dth1), float(dth2)], tau2=float(tau2), tau3=float(tau3))
half_pi = lower(pi / 2)
cos_cache = {}


def coslow(n, dth):
    if (n, dth) not in cos_cache:
        cos_cache[n, dth] = lower(afrac(n * dth).cos()) if n * dth < half_pi else F(0)
    return cos_cache[n, dth]


d1, d2 = degs_npz
anorm = norms_npz
K = sum(anorm)
res_max = max(F(r["residual"]) for r in recs)
def_max = max(F(r["linear_defect"]) for r in recs)
radii = sorted({F(b["radius"]) for b in recs[0]["balls"]}, reverse=True)


# A radius is usable only if every node supplies its crude enclosure.
M0={}
counts={}
for row in recs:
    sample={F(ball["radius"]):F(ball["m0"]) for ball in row["balls"]}
    assert len(sample)==len(row["balls"])
    for radius,value in sample.items():
        M0[radius]=max(M0.get(radius,F(0)),value)
        counts[radius]=counts.get(radius,0)+1
M0={q:(M0[q] if counts[q]==len(recs) else None) for q in radii}


def attempt(k1, k2, rho0, rhoh, n_eps, n_d):
    """exact check with the given kappas, balls and truncation degrees"""
    out = dict(kappa=[str(k1), str(k2)], rho0=str(rho0), rhoh=str(rhoh))
    tau1 = sum(cn[a][b] * (k1 ** a * k2 ** b - 1) for a in range(m1 + 1) for b in range(m2 + 1))
    rho_t = tau1 + tau2 + tau3
    out.update(tau1=float(tau1), rho_t=float(rho_t))
    if not rho_t < rho0:
        return out, "tube leaves the ball"
    M = M0[rho0]
    L1 = M / (rho0 - rho_t)
    Hs1 = 4 * M / (rho0 - rho_t) ** 2
    a1 = (k1 + 1 / k1) / 2; a2 = (k2 + 1 / k2) / 2
    T_E = 4 * B * (abs(F_C) + H1 * a1) + abs(R_C) + H2 * a2
    M_res = M + T_E
    K_E = sum(anorm[i * (d2 + 1) + j] * a1 ** i * a2 ** j for i in range(d1 + 1) for j in range(d2 + 1))
    M_def = 1 + K_E * L1
    res_nodes = res_max + L1 * tau3
    def_nodes = def_max + K_E * Hs1 * tau3
    S1 = (k1 + 1) / (k1 - 1); S2 = (k2 + 1) / (k2 - 1)

    def bound(nodes_value, Mx, na, nb):
        ca, cb = coslow(na, dth1), coslow(nb, dth2)
        if ca <= 0 or cb <= 0:
            return None
        rem = 2 * k1 ** (-na) / (k1 - 1) * S2 + S1 * 2 * k2 ** (-nb) / (k2 - 1)
        return (nodes_value + Mx * rem) / (ca * cb) + Mx * rem

    eps = bound(res_nodes, M_res, *n_eps)
    d = bound(def_nodes, M_def, *n_d)
    if eps is None or d is None:
        return out, "not enough nodes"
    out.update(M=float(M), residual_nodes=float(res_nodes), defect_nodes=float(def_nodes), eps=float(eps), n_eps=list(n_eps), d=float(d), n_d=list(n_d),
               K=float(K), K_E=float(K_E))
    if not d < 1:
        return out, "defect bound >= 1"
    if M0.get(rhoh) is None:
        return out, "no crude bound for the Hessian ball"
    Hs = M0[rhoh] * (F(5, 2) / rhoh) ** 2
    beta = (1 - d) / (2 * Hs * K * K)
    beta = F(int(beta * 10 ** 40), 10 ** 40)
    c = d + Hs * K * K * beta
    out.update(hessian=float(Hs), beta=float(beta), contraction=float(c), slack=float((1 - c) * beta - eps))
    if not (c < 1 and eps <= (1 - c) * beta):
        return out, "residual too large for the ball"
    if not tau2 + tau3 + K * beta <= rhoh / 5:
        return out, "ball leaves the domain of the Hessian bound"
    dist = K * eps / (1 - c)
    pad = tau2 + tau3 + dist
    xmin = min(F(r["x_min"]) for r in recs) - pad
    xmax = max(F(r["x_max"]) for r in recs) + pad
    delta_up = max(F(r["delta_upper"]) for r in recs)
    out.update(distance=float(dist), x_min=float(xmin), x_max=float(xmax), r_max=float(delta_up * xmax))
    if not (xmin > 0 and 2 * delta_up * xmax < 1):
        return out, "the solids do not stay inside the cell"
    if len(sys.argv)>7 and not (c<F(sys.argv[6]) and delta_up*xmax<F(sys.argv[7])):
        return out, "requested reporting bounds are not attained"
    return out, None


# ---- a search in floating point for good parameters (a proposal; the exact check above decides) ----------------------
import math
cnf = [[float(v) for v in row] for row in cn]
anf = [float(v) for v in anorm]
dth1f, dth2f, tau23f = float(dth1), float(dth2), float(tau2 + tau3)
resf, deff, Kf = float(res_max), float(def_max), float(K)


def propose(k1, k2, rho0, rhoh):
    tau1 = sum(cnf[a][b] * (k1 ** a * k2 ** b - 1) for a in range(m1 + 1) for b in range(m2 + 1))
    rho_t = tau1 + tau23f
    if rho_t >= 0.98 * float(rho0) or M0.get(rhoh) is None:
        return None
    M = float(M0[rho0]); L1 = M / (float(rho0) - rho_t)
    a1 = (k1 + 1 / k1) / 2; a2 = (k2 + 1 / k2) / 2
    K_E = sum(anf[i * (d2 + 1) + j] * a1 ** i * a2 ** j for i in range(d1 + 1) for j in range(d2 + 1))
    M_res = M + 10.0; M_def = 1 + K_E * L1
    S1 = (k1 + 1) / (k1 - 1); S2 = (k2 + 1) / (k2 - 1)

    def best(nodes_value, Mx):
        # Floating point proposes two truncation degrees. attempt() checks both
        # independently with rational bounds for the cosines and the remainders.
        na=np.arange(1,int(1.5707/dth1f)+1)
        nb=np.arange(1,int(1.5707/dth2f)+1)
        ta=(2*S2/(k1-1))*k1**(-na.astype(float))
        tb=(2*S1/(k2-1))*k2**(-nb.astype(float))
        rem=ta[:,None]+tb[None,:]
        ca_cb=np.cos(na*dth1f)[:,None]*np.cos(nb*dth2f)[None,:]
        values=np.where((ca_cb>=1e-6)&(Mx*ta[:,None]<=1e3),
                        (nodes_value+Mx*rem)/ca_cb+Mx*rem,np.inf)
        ia,ib=np.unravel_index(np.argmin(values),values.shape)
        if not np.isfinite(values[ia,ib]):return None
        return float(values[ia,ib]),int(na[ia]),int(nb[ib])

    e = best(resf, M_res); d = best(deff, M_def)
    if e is None or d is None or d[0] >= 1:
        return None
    Hs = float(M0[rhoh]) * (2.5 / float(rhoh)) ** 2
    beta = (1 - d[0]) / (2 * Hs * Kf * Kf)
    c = d[0] + Hs * Kf * Kf * beta
    score = ((1 - c) * beta - e[0]) / beta
    return score, e[1:], d[1:]


best = None
why = {}
cands = []
kgrid = [1.1, 1.15, 1.2, 1.25, 1.3, 1.4, 1.5, 1.6, 1.8, 2.0, 2.25, 2.5, 3.0, 3.5, 4.0, 5.0, 6.0, 8.0]
for rho0 in [x for x in radii if M0[x] is not None]:
    for rhoh in (F(1, 12), F(1, 20), F(1, 40)):
        for k1 in kgrid:
            for k2 in kgrid:
                p = propose(k1, k2, rho0, rhoh)
                if p is not None and p[0] > 0:
                    cands.append((p[0], k1, k2, rho0, rhoh, p[1], p[2]))
cands.sort(key=lambda c: -c[0])
for score, k1, k2, rho0, rhoh, n_eps, n_d in cands[:5]:
    out, err = attempt(F(k1).limit_denominator(100), F(k2).limit_denominator(100), rho0, rhoh, n_eps, n_d)
    if err is None:
        best = out
        break
    why[err] = out
if best is None:
    rep.update(certified=False, failures=why)
    print("NOT CERTIFIED:", json.dumps(rep))
    sys.exit(1)
rep.update(best)
rep["tied"] = tied
rep["certified"] = tied["not_checked"] == 0
rep["seconds"] = sum(r.get("seconds", 0) for r in recs)
rep["check_seconds"] = round(time.time() - t0, 1)
if not rep["certified"]:
    print("INEQUALITIES HOLD, NOT CERTIFIED (only every %d-th node was checked against the family):" % VERIFY, json.dumps(rep))
    sys.exit(2)
print("CERTIFIED on f in [%s, %s], r in [%s, %s]:" % (rep["f_interval"][0], rep["f_interval"][1], rep["r_interval"][0], rep["r_interval"][1]), json.dumps(rep))
target = sys.argv[5] if len(sys.argv)>5 else prefix.replace("%05d.json","")+"_certificate.json"
with open(target,"w") as stream:json.dump(rep,stream,indent=1)
