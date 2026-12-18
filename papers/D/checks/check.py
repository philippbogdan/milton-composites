#!/usr/bin/env python3
"""Recompute every number and formula printed in paper.tex that a reader could recompute.

Run:  ./checks/run.sh      (or: python checks/check.py)
Writes checks/TABLE.md, one row per printed item, and exits non-zero if any check fails.
Needs sympy and numpy only.
"""
import sys, math, random, pathlib
import sympy as sp
import numpy as np

ROWS = []
FAIL = []

def row(cid, where, item, ok, how):
    ROWS.append((cid, where, item, "pass" if ok else "FAIL", how))
    if not ok:
        FAIL.append(cid)

I = sp.I
R = sp.Rational
z, f, u = sp.symbols("z f u")
s = z - 1


def K(f_, u_, z_):
    s_ = z_ - 1
    return 1 + f_ * s_ - f_ * (1 - f_) * s_**2 / (3 * (1 + u_ * s_))


def lam(j, th, U, V):
    """Laminate [U,V]_{j,th} of two diagonal tensors, formula (2) of the paper."""
    out = []
    for k in range(3):
        a, b = U[k], V[k]
        out.append(sp.simplify(1 / (th / a + (1 - th) / b)) if k == j else sp.simplify(th * a + (1 - th) * b))
    return out


def swap(U, i, j):
    V = list(U)
    V[i], V[j] = U[j], U[i]
    return V


def zero(expr):
    return sp.simplify(sp.together(expr)) == 0


# ---------------------------------------------------------------- Section 2
P = [z, z, z]
Q = [sp.Integer(1)] * 3
h = f + 3 * u - 1
thA, thB, thC, thD = h, u / h, (1 - f - u) / u, f / (2 * (h - u))
A = lam(2, thA, P, Q)
B = lam(0, thB, Q, A)
C = lam(1, thC, B, A)
D = lam(2, thD, C, Q)
E = lam(2, R(1, 3), swap(D, 2, 0), swap(D, 2, 1))
Fm = lam(0, R(1, 2), E, swap(E, 1, 2))

row("T1.F", "Theorem 1", "F = K_f(u,z) I for the six-stage laminate, all f, u, z",
    all(zero(x - K(f, u, z)) for x in Fm), "symbolic, formula (2) applied six times")

A_p = [1 + h * s, 1 + h * s, (1 + s) / (1 + (1 - h) * s)]
B_p = [(1 + h * s) / (1 + u * s), 1 + (h - u) * s, (1 + (1 - u) * s) / (1 + (1 - h) * s)]
c_p = (1 + h * s) * (1 + (h - u) * s) / (1 + u * s)
C_p = [c_p, c_p, (1 + (f + u) * s) / (1 + (1 - h) * s)]
T_p = 1 + f * s * (2 + h * s) / (2 * (1 + u * s))
N_p = (1 + (f + u) * s) / (1 + u * s)
row("T1.A", "Theorem 1, proof", "entries of A", all(zero(x - y) for x, y in zip(A, A_p)), "symbolic")
row("T1.B", "Theorem 1, proof", "entries of B", all(zero(x - y) for x, y in zip(B, B_p)), "symbolic")
row("T1.C", "Theorem 1, proof", "entries of C, and c", all(zero(x - y) for x, y in zip(C, C_p)), "symbolic")
row("T1.D", "Theorem 1, proof", "D = diag(T,T,N), T and N", all(zero(x - y) for x, y in zip(D, [T_p, T_p, N_p])), "symbolic")
row("T1.E", "Theorem 1, proof", "E = diag((N+2T)/3,(2N+T)/3,T)",
    all(zero(x - y) for x, y in zip(E, [(N_p + 2 * T_p) / 3, (2 * N_p + T_p) / 3, T_p])), "symbolic")
row("T1.mean", "Theorem 1, proof", "(N+2T)/3 = (3+3(f+u)s+fhs^2)/(3(1+us)) = K_f(u,z)",
    zero((N_p + 2 * T_p) / 3 - (3 + 3 * (f + u) * s + f * h * s**2) / (3 * (1 + u * s))) and zero((N_p + 2 * T_p) / 3 - K(f, u, z)), "symbolic")
row("T1.id", "Theorem 1, proof", "(1+fs)(1+us) - f(1-f)s^2/3 = 1+(f+u)s+fhs^2/3",
    zero((1 + f * s) * (1 + u * s) - f * (1 - f) * s**2 / 3 - (1 + (f + u) * s + f * h * s**2 / 3)), "symbolic")
# volume fractions of material 1
fA = thA
fB = (1 - thB) * fA
fC = thC * fB + (1 - thC) * fA
fD = thD * fC
row("T1.frac", "Theorem 1, proof", "material 1 fills h, h-u, 2(h-u), f of A, B, C, D",
    zero(fA - h) and zero(fB - (h - u)) and zero(fC - 2 * (h - u)) and zero(fD - f), "symbolic")
row("T1.gap", "Theorem 1, proof", "2(h-u)-f = 4u-(2-f)", zero(2 * (h - u) - f - (4 * u - (2 - f))), "symbolic")
# shares in (0,1) exactly on the stated range: sample
rng = random.Random(0)
ok = True
for _ in range(20000):
    ff = rng.uniform(0.001, 0.999)
    uu = rng.uniform((1 - ff) / 3, 1 - ff / 3)
    hh = ff + 3 * uu - 1
    inside = ff < 2 / 3 and (2 - ff) / 4 < uu < min((2 - ff) / 3, 1 - ff)
    try:
        sh = [hh, uu / hh, (1 - ff - uu) / uu, ff / (2 * (hh - uu))]
        valid = all(0 < x < 1 for x in sh)
    except ZeroDivisionError:
        valid = False
    ok &= (inside == valid)
row("T1.range", "Theorem 1", "the four shares lie in (0,1) exactly for (2-f)/4<u<min((2-f)/3,1-f), f<2/3", ok, "20000 random (f,u) on the arc")
sub = {f: R(1, 4), u: R(1, 2)}
row("T1.shares", "Theorem 1", "at f=1/4, u=1/2 the shares are 3/4, 2/3, 1/2, 1/2 (then 1/3, 1/2)",
    [x.subs(sub) for x in (thA, thB, thC, thD)] == [R(3, 4), R(2, 3), R(1, 2), R(1, 2)], "exact")
row("T1.law", "Theorem 1", "F = (z^2+10z+5)/(8(z+1)) at f=1/4, u=1/2",
    zero(K(R(1, 4), R(1, 2), z) - (z**2 + 10 * z + 5) / (8 * (z + 1))), "symbolic")
# poles
den3 = sp.denom(sp.together(A_p[2]))
row("T1.pole", "after Theorem 1", "A, B, C carry the pole s=-1/(1-h) on axis 3, D has only s=-1/u",
    all(zero(sp.denom(sp.together(X[2])).subs(z, 1 - 1 / (1 - h))) for X in (A, B, C))
    and all(sp.simplify(sp.denom(sp.together(x)) / (1 + u * s)).is_constant() or zero(sp.denom(sp.together(x)).subs(z, 1 - 1 / u)) for x in D)
    and not zero(sp.denom(sp.together(D[2])).subs(z, 1 - 1 / (1 - h))), "symbolic")
# end points: LB1 and LA
C_end = [x.subs(u, (2 - f) / 4) for x in C]
D_end = [x.subs(u, (2 - f) / 4) for x in D]
row("T1.LB1", "after Theorem 1", "at u=(2-f)/4 the last share of D is 1 and D=C",
    zero(thD.subs(u, (2 - f) / 4) - 1) and all(zero(x - y) for x, y in zip(C_end, D_end)), "symbolic")
row("T1.LA", "after Theorem 1", "at u=(2-f)/3 the share of A is 1 (A=P)", zero(thA.subs(u, (2 - f) / 3) - 1), "symbolic")

# ---------------------------------------------------------------- Lemma 2 and Theorem 3 (below LB1)
def check_below():
    l = sp.symbols("l")
    def lm(j, th, U, V):
        return [sp.cancel(1 / (th / U[k_] + (1 - th) / V[k_])) if k_ == j else sp.cancel(th * U[k_] + (1 - th) * V[k_]) for k_ in range(3)]
    def form(c, p, q):
        return [sp.cancel((1 + (c + p[j]) * s + q[j] * s**2) / (1 + p[j] * s)) for j in range(3)]
    def same(U, V):
        return all(sp.cancel(a - b) == 0 for a, b in zip(U, V))
    t = 1 - h; w = h - u; g = w * (t - u)
    H = sp.expand(2 * (1 - u) * l**2 + 2 * g * l - h * g)
    k = h - l; eta = (t - u + 2 * l) / (w + l); la = (k - u) / (k - l); mu = (k - u) / (k - w)
    Pm = [z, z, z]; Qm = [sp.Integer(1)] * 3
    # Lemma 2 with generic letters
    c, c2, th, p1, p2, p3, r1, q1, q2, q3, x2, x3, hh = sp.symbols("c c2 theta p1 p2 p3 r1 q1 q2 q3 x2 x3 hh")
    def gform(c_, p, q):
        return [(1 + (c_ + p[j]) * s + q[j] * s**2) / (1 + p[j] * s) for j in range(3)]
    def rot(v, i):
        # put the first entry of v on axis i, the two others in order on the other axes
        out = list(v[1:]); out.insert(i, v[0]); return out
    oka = same(Qm, gform(0, (p1, p2, 1 + hh - p1 - p2), (0, 0, 0)))
    okb = True; okc = True
    for i in range(3):
        okb &= same(lm(i, c, Pm, Qm), gform(c, rot((1 - c, p2, hh - p2), i), rot((0, c * p2, c * (hh - p2)), i)))
        cA = 1 + hh - p1 - p2 - p3; cB = 1 + hh - r1 - p2 - p3
        MA = gform(cA, rot((p1, p2, p3), i), rot((q1, q2, q3), i)); MB = gform(cB, rot((r1, p2, p3), i), rot((q1, x2, x3), i))
        okc &= same(lm(i, th, MA, MB), gform(th * cA + (1 - th) * cB, rot((th * p1 + (1 - th) * r1, p2, p3), i), rot((q1, th * q2 + (1 - th) * x2, th * q3 + (1 - th) * x3), i)))
    # (d): q3 is fixed by the second sum, theta puts the mean on axis 1, then equal shares normal to e_1
    hd = c + 3 * u - 1; qbar = c * hd / 3; q3d = c * hd - q1 - q2
    Md = gform(c, (u, u, u), (q1, q2, q3d))
    thd = (qbar - q3d) / (q1 - q3d)
    Xd = lm(1, thd, Md, [Md[2], Md[1], Md[0]])
    okd = same(Xd, gform(c, (u, u, u), (qbar, q2, q1 + q3d - qbar)))
    Yd = lm(0, R(1, 2), Xd, [Xd[0], Xd[2], Xd[1]])
    Kc = 1 + c * s - c * (1 - c) * s**2 / (3 * (1 + u * s))
    okd &= all(sp.cancel(y - Kc) == 0 for y in Yd)
    row("L2", "Lemma 2", "(a) the forms of Q, (b) the forms of a simple laminate and (c) the form of a laminate of two forms, for each axis, (d) the two laminations that give K_c(u,z) I",
        oka and okb and okc and okd, "symbolic, generic letters")
    S = lm(2, h, Pm, Qm); Rr = lm(0, 1 - u, Pm, Qm)
    M1 = lm(0, w / h, S, Qm); M2 = lm(1, l / u, S, M1); M3 = lm(2, eta, M2, Qm)
    M4 = lm(0, R(1, 2), M3, [M3[0], M3[2], M3[1]])
    row("T3.SQR", "Theorem 3, proof", "the two forms each of S, Q and R",
        same(S, form(h, (0, h, t), (0, h * h, 0))) and same(S, form(h, (u, w, t), (h * u, h * w, 0)))
        and same(Qm, form(0, (h, h, t), (0, 0, 0))) and same(Qm, form(0, (u, k, 1 + w - k), (0, 0, 0)))
        and same(Rr, form(1 - u, (u, l, k), (0, (1 - u) * l, (1 - u) * k))) and same(Rr, form(1 - u, (u, u, w), (0, (1 - u) * u, (1 - u) * w))),
        "symbolic in f, u, l, z")
    c3 = eta * (w + l)
    row("T3.M14", "Theorem 3, proof", "the forms of M_1, M_2, M_3 and of M_4 before H(l)=0 is used, computed by (2) from the pure materials",
        same(M1, form(w, (u, h, t), (0, h * w, 0))) and same(M2, form(w + l, (u, k, t), (h * l, h * w, 0)))
        and same(M3, form(c3, (u, k, k), (eta * h * l, eta * h * w, 0)))
        and same(M4, form(c3, (u, k, k), (eta * h * l, eta * h * w / 2, eta * h * w / 2))),
        "symbolic in f, u, l, z")
    row("T3.H", "Theorem 3, proof", "H(l) = 0 is eta h w = 2(1-u) l, and eta is the share with eta t + (1-eta)(1+w-k) = k",
        sp.cancel((eta * h * w - 2 * (1 - u) * l) * (w + l) + H) == 0 and sp.cancel(eta * t + (1 - eta) * (1 + w - k) - k) == 0, "symbolic")
    M4t = form(c3, (u, k, k), (eta * h * l, (1 - u) * l, (1 - u) * l))
    c5 = la * (1 - u) + (1 - la) * c3; q5 = (1 - la) * eta * h * l
    M5 = lm(1, la, Rr, M4t)
    M5t = form(c5, (u, u, k), (q5, (1 - u) * l, (1 - u) * w))
    M6 = lm(2, mu, Rr, M5t)
    c6 = mu * (1 - u) + (1 - mu) * c5
    q6 = ((1 - mu) * q5, mu * (1 - u) * u + (1 - mu) * (1 - u) * l, (1 - u) * w)
    row("T3.M56", "Theorem 3, proof", "the forms of M_5 and M_6, with poles (u,u,k) and (u,u,u), and c_6 = f",
        same(M5, M5t) and same(M6, form(c6, (u, u, u), q6)) and sp.cancel(c6 - f) == 0, "symbolic in f, u, l, z, from the form of M_4 with (1-u) l")
    row("T3.poles", "Theorem 3, proof", "the poles and coefficients that change: u in M_1, k in M_2, u in M_5 and M_6, (1-u)w in M_5",
        all(sp.cancel(x) == 0 for x in (w / h * 0 + (1 - w / h) * h - u, l / u * w + (1 - l / u) * h - k, la * l + (1 - la) * k - u, mu * w + (1 - mu) * k - u, la * k + (1 - la) * l - (k + l - u))), "symbolic")
    b = 2 * h - 1
    Pf = 18 * u**2 + (9 * f - 23) * u + f**2 - 6 * f + 7
    r0 = (23 - 9 * f - sp.sqrt(9 * f**2 + 18 * f + 25)) / 36
    row("T3.order", "Theorem 3, proof", "w = f+2u-1, t-u = 2-f-4u, u-w = 1-f-u, (2h-1)-w = u-t, w-t+u = 2h-1, H(2h-1) = -(w+2h-1) pi_f(u)",
        all(sp.expand(x) == 0 for x in (w - (f + 2 * u - 1), t - u - (2 - f - 4 * u), u - w - (1 - f - u), b - w - (u - t), w - t + u - b, H.subs(l, b) + (w + b) * Pf)), "symbolic")
    row("T3.pi", "Theorem 3, proof", "pi_f at 1/2, (1-f)/2, 1/2-f/3, (2-f)/4, 1-f is f(f-3/2), f(f+1), f/6, -f(f+2)/8, 2(5f^2-5f+1), and r_0(f) is a root",
        zero(Pf.subs(u, R(1, 2)) - f * (f - R(3, 2))) and zero(Pf.subs(u, (1 - f) / 2) - f * (f + 1)) and zero(Pf.subs(u, R(1, 2) - f / 3) - f / 6)
        and zero(Pf.subs(u, (2 - f) / 4) + f * (f + 2) / 8) and zero(Pf.subs(u, 1 - f) - 2 * (5 * f**2 - 5 * f + 1)) and sp.simplify(Pf.subs(u, r0)) == 0
        and sp.simplify(sp.diff(Pf, u).subs(u, r0)).subs(f, R(1, 3)) < 0, "symbolic")
    r14 = r0.subs(f, R(1, 4)); r12 = float(r0.subs(f, R(1, 2)))
    row("T3.num", "Theorem 3, abstract, after Corollary 4", "r_0(1/4) = (83 - sqrt 481)/144 is about 0.42409 (0.4241), 7/12 is about 0.5833, at f = 1/2 the ends r_0 and 1 - r_0 are about 0.34664 and 0.65336, roots of 5f^2-5f+1 are (5 -+ sqrt 5)/10",
        sp.simplify(r14 - (83 - sp.sqrt(481)) / 144) == 0 and abs(float(r14) - 0.42409) < 5e-6 and abs(7 / 12 - 0.5833) < 5e-5
        and abs(r12 - 0.34664) < 5e-6 and abs(1 - r12 - 0.65336) < 5e-6 and float(r14) <= 0.42409 and float(r14) <= 0.4241 and 0.5833 <= 7 / 12
        and sp.simplify((5 * f**2 - 5 * f + 1).subs(f, (5 + sp.sqrt(5)) / 10)) == 0 and sp.simplify((5 * f**2 - 5 * f + 1).subs(f, (5 - sp.sqrt(5)) / 10)) == 0, "exact and decimal")
    # the whole laminate in floating point, with the three steps that make it isotropic
    def lmn(j, th_, U, V):
        out = [th_ * U[k_] + (1 - th_) * V[k_] for k_ in range(3)]
        out[j] = 1 / (th_ / U[j] + (1 - th_) / V[j])
        return out
    rng = np.random.default_rng(7)
    fc = (5 + 5**0.5) / 10
    worst = 0.0; cnt = 0; ok = True; maxeta = 0.0; maxst = 0
    while cnt < 20000:
        ff = rng.uniform(0.001, fc - 0.001)
        rr0 = (23 - 9 * ff - (9 * ff * ff + 18 * ff + 25)**0.5) / 36
        top = min((2 - ff) / 4, 1 - ff)
        ok &= rr0 < top
        uu = rr0 if cnt % 50 == 0 else rng.uniform(rr0, top)
        zz = rng.uniform(0.05, 20) * np.exp(1j * rng.uniform(-3.1, 3.1))
        hh_ = ff + 3 * uu - 1; tt = 1 - hh_; ww = hh_ - uu; gg = ww * (tt - uu)
        ll = ((gg * gg + 2 * (1 - uu) * hh_ * gg)**0.5 - gg) / (2 * (1 - uu)); kk = hh_ - ll
        ee = (tt - uu + 2 * ll) / (ww + ll)
        sh = [ww / hh_, ll / uu, (kk - uu) / (kk - ll), (kk - uu) / (kk - ww)]
        ok &= all(0 < x < 1 for x in sh) and 0 < ee <= 1 + 1e-12 and 0 < ll < ww < uu < kk < hh_
        maxeta = max(maxeta, ee)
        Pn = [zz] * 3; Qn = [1.0] * 3
        Sn = lmn(2, hh_, Pn, Qn); Rn = lmn(0, 1 - uu, Pn, Qn)
        m1 = lmn(0, sh[0], Sn, Qn); m2 = lmn(1, sh[1], Sn, m1); m3 = lmn(2, min(ee, 1.0), m2, Qn)
        m4 = lmn(0, 0.5, m3, [m3[0], m3[2], m3[1]]); m5 = lmn(1, sh[2], Rn, m4); m6 = lmn(2, sh[3], Rn, m5)
        # Lemma 2(d): the q of M_6 from its entries, the axes ordered by q, two laminations
        ss = zz - 1
        qn = [((x * (1 + uu * ss) - 1 - (ff + uu) * ss) / ss**2) for x in m6]
        ok &= max(abs(q_.imag) for q_ in qn) < 1e-7 * (1 + 1 / abs(ss)**2) and abs(sum(qn).real - ff * hh_) < 1e-7 * (1 + 1 / abs(ss)**2)
        ordr = sorted(range(3), key=lambda j_: qn[j_].real); a_, d_, b_ = ordr
        qb = ff * hh_ / 3
        thn = (qb - qn[b_].real) / (qn[a_].real - qn[b_].real)
        ok &= -1e-9 <= thn <= 1 + 1e-9
        sw = list(m6); sw[a_], sw[b_] = m6[b_], m6[a_]
        xn = lmn(d_, thn, m6, sw)
        sw2 = list(xn); sw2[b_], sw2[d_] = xn[d_], xn[b_]
        fin = lmn(a_, 0.5, xn, sw2)
        stages = 1 + (6 if ee < 1 - 1e-12 else 5) + 2
        maxst = max(maxst, stages)
        Kn = 1 + ff * (zz - 1) - ff * (1 - ff) * (zz - 1)**2 / (3 * (1 + uu * (zz - 1)))
        worst = max(worst, max(abs(x - Kn) for x in fin) / abs(Kn))
        cnt += 1
    row("T3.F", "Theorem 3", "for f below (5+sqrt 5)/10 and r_0(f) <= u < min((2-f)/4, 1-f): the range is not empty, the shares lie in (0,1], 0<l<w<u<k<h, the share of Lemma 2(d) lies in [0,1], and the laminate, of at most nine stages, has the tensor K_f(u,z) I",
        bool(ok) and worst < 1e-8 and maxst == 9, "20000 random (f, u, z), every fiftieth at u = r_0(f), built from the pure materials in floating point: largest relative error %.1e, largest eta %.6f, most stages %d" % (worst, maxeta, maxst))
    row("C4.range", "Corollary 4", "the conditions of Theorem 3 on (1-f, 1-u) are f > (5-sqrt 5)/10 and max((3-f)/4, 1-f) < u <= 1 - r_0(1-f)",
        zero(1 - (2 - (1 - f)) / 4 - (3 - f) / 4) and sp.simplify(1 - (5 + sp.sqrt(5)) / 10 - (5 - sp.sqrt(5)) / 10) == 0, "symbolic")
    # the closed intervals after Corollary 4: the stretches and the points of Table 1 leave no hole
    okI = True
    for ff in np.linspace(0.005, 0.72, 300):
        rr0 = (23 - 9 * ff - (9 * ff * ff + 18 * ff + 25)**0.5) / 36
        end = min((2 - ff) / 3, 1 - ff)
        pieces = [(rr0, min((2 - ff) / 4, 1 - ff))]
        if ff < 2 / 3:
            pieces.append(((2 - ff) / 4, min((2 - ff) / 3, 1 - ff)))
        pts = {(2 - ff) / 4 if ff <= 2 / 3 else None, 1 - ff, (2 - ff) / 3}
        okI &= abs(pieces[-1][1] - end) < 1e-12 and (end in pts or any(abs(end - p_) < 1e-12 for p_ in pts if p_ is not None))
        if len(pieces) == 2:
            okI &= abs(pieces[0][1] - pieces[1][0]) < 1e-12
    row("C4.closed", "after Corollary 4", "for f below (5+sqrt 5)/10 the stretches of Theorems 1 and 3 with the points (2-f)/4, (2-f)/3 or 1-f of Table 1 fill r_0(f) <= u <= min((2-f)/3, 1-f)",
        bool(okI), "300 values of f: the pieces abut at (2-f)/4 and end at a point of Table 1")
    def table1(ff):
        pts = [(1 - ff) / 3, 1 - ff / 3, (1 - ff) / 2, 1 - ff / 2, 1 - ff, (2 - ff) / 3]
        if ff <= 2 / 3:
            pts.append((2 - ff) / 4)
        if ff >= 1 / 3:
            pts.append((3 - ff) / 4)
        return pts
    def r0n(ff):
        return (23 - 9 * ff - (9 * ff * ff + 18 * ff + 25)**0.5) / 36
    okM = True; most = 0
    for ff in np.linspace(0.0007, 0.9993, 2001):
        if ff < fc:
            lo, hi = r0n(ff), min((2 - ff) / 3, 1 - ff)
            inside = {round(p_, 12) for p_ in table1(ff) if lo - 1e-12 <= p_ <= hi + 1e-12}
            most = max(most, len(inside))
            okM &= all(any(abs(p_ - q_) < 1e-9 for q_ in ((2 - ff) / 4, (2 - ff) / 3, 1 - ff)) for p_ in inside)
        if ff > 1 - fc:
            # mirror: pieces (max((2-f)/3,1-f), (3-f)/4) for f > 1/3 and (max((3-f)/4,1-f), 1-r_0(1-f)], joined by points of Table 1
            lo = max((2 - ff) / 3, 1 - ff); hi = 1 - r0n(1 - ff)
            okM &= lo < hi and any(abs(lo - p_) < 1e-12 for p_ in table1(ff))
            mid = max((3 - ff) / 4, 1 - ff)
            okM &= lo <= mid < hi and any(abs(mid - p_) < 1e-12 for p_ in table1(ff))
            okM &= (ff > 1 / 3) or abs(mid - lo) < 1e-12
    row("C4.mirror", "after Corollary 4, abstract", "for f above (5-sqrt 5)/10 the mirrored stretches with points of Table 1 fill max((2-f)/3, 1-f) <= u <= 1 - r_0(1-f), and the interval r_0(f) <= u <= min((2-f)/3, 1-f) contains at most two points of Table 1, each one of (2-f)/4, (2-f)/3, 1-f",
        bool(okM) and most == 2, "2001 values of f")
check_below()

# the y-transform of Kern, Miller and Milton, Eq. (13), on the arc: y = h e1 + (2-h) e2
e1, e2 = sp.symbols("e1 e2")
eps_arc = e2 * K(f, u, e1 / e2)
y_arc = -(1 - f) * e1 - f * e2 + f * (1 - f) * (e1 - e2)**2 / (f * e1 + (1 - f) * e2 - eps_arc)
row("known.y", "Table 1", "on the arc the y-transform is h e1 + (2-h) e2, so y=2e2, e1+e2, f2e2+(1-f)2e1 are u=(1-f)/3, (2-f)/3, 1-f",
    zero(y_arc - (h * e1 + (2 - h) * e2))
    and zero((h).subs(u, (1 - f) / 3)) and zero(h.subs(u, (2 - f) / 3) - 1) and zero(h.subs(u, 1 - f) - 2 * (1 - f))
    and zero(h.subs(u, 1 - f / 3) - 2), "symbolic, with Eqs. (13), (21), (24) of Kern, Miller and Milton")
# coated cylinders, their Eq. (18): y = f 2e2 + (1-f)(3/4 2e2 + 1/4 2e1)  -> coefficient of e1 is (1-f)/2
row("known.CC", "Table 1", "coated cylinders: u=(1-f)/2 and, exchanged, 1-f/2",
    zero(h.subs(u, (1 - f) / 2) - (1 - f) / 2) and zero((2 - h).subs(u, 1 - f / 2) - f / 2), "symbolic, with their Eqs. (18), (19)")
# LB1 by their Eq. (28): y = f4 yCC1 + (1-f4) yL with the blocks at their own fractions
f4 = thC.subs(u, (2 - f) / 4)
fBv = (h - u).subs(u, (2 - f) / 4)
hv = h.subs(u, (2 - f) / 4)
coef_e1 = f4 * (1 - fBv) / 2 + (1 - f4) * 2 * (1 - hv)
row("known.LB1", "Table 1", "LB1 sits at u=(2-f)/4 (their Eq. (28)); LB2 at (3-f)/4 by exchange",
    zero(coef_e1 - hv) and zero(1 - (2 - (1 - f)) / 4 - (3 - f) / 4), "symbolic")

# the arc (1) passes through the classical geometries: coated spheres at its ends, the isotropic mean of a simple laminate
C3s_ = lambda k_, q_, t_: q_ + 3 * t_ * q_ * (k_ - q_) / (3 * q_ + (1 - t_) * (k_ - q_))
row("arc.pts", "Section 1, (1)", "(1) gives the coated spheres at u=(1-f)/3 and u=1-f/3, and at u=1-f the mean of the simple laminate",
    zero(e2 * K(f, (1 - f) / 3, e1 / e2) - C3s_(e1, e2, f)) and zero(e2 * K(f, 1 - f / 3, e1 / e2) - C3s_(e2, e1, 1 - f))
    and zero(e2 * K(f, 1 - f, e1 / e2) - (2 * (f * e1 + (1 - f) * e2) + 1 / (f / e1 + (1 - f) / e2)) / 3), "symbolic")

# Theorem 1, proof: the lower bound exceeds (1-f)/3 and (1-f)/2
row("T1.low", "Theorem 1, proof", "(2-f)/4 - (1-f)/3 = (2+f)/12 and (2-f)/4 - (1-f)/2 = f/4 are positive, h-u = f+2u-1",
    zero((2 - f) / 4 - (1 - f) / 3 - (2 + f) / 12) and zero((2 - f) / 4 - (1 - f) / 2 - f / 4) and zero(h - u - (f + 2 * u - 1)), "symbolic")

# Corollary 4
row("C2.steps", "Corollary 4, proof", "1/z - 1 = -s/z, z - (1-f)s = 1 + fs, z - (1-u)s = 1 + us",
    zero(1 / z - 1 + s / z) and zero(z - (1 - f) * s - (1 + f * s)) and zero(z - (1 - u) * s - (1 + u * s)), "symbolic")
row("C2.id", "Corollary 4", "K_f(u,z) = z K_{1-f}(1-u,1/z)", zero(K(f, u, z) - z * K(1 - f, 1 - u, 1 / z)), "symbolic")
fp, up = 1 - f, 1 - u
row("C2.range", "Corollary 4", "conditions of Theorem 1 on (1-f,1-u) are max((2-f)/3,1-f)<u<(3-f)/4, f>1/3",
    zero(1 - (2 - fp) / 4 - (3 - f) / 4) and zero(1 - (2 - fp) / 3 - (2 - f) / 3) and zero(1 - (1 - fp) - (1 - f)), "symbolic")
half = R(1, 2)
row("C2.half", "after Corollary 4", "at f=1/2 the stretches are (3/8,1/2) and (1/2,5/8)",
    ((2 - half) / 4, min((2 - half) / 3, 1 - half)) == (R(3, 8), R(1, 2)) and (max((2 - half) / 3, 1 - half), (3 - half) / 4) == (R(1, 2), R(5, 8)), "exact")

# Corollary 5
E1, E2, F4 = -1 + I, 1 + I, R(1, 4)
uu = sp.symbols("uu", real=True)
val = sp.simplify(E2 * K(F4, uu, E1 / E2))
im = sp.simplify(sp.im(val))
row("C3.im", "after Corollary 5", "Im eps_* = 1 + 1/(8(u^2+(1-u)^2)) on the arc of the example",
    sp.simplify(im - (1 + 1 / (8 * (uu**2 + (1 - uu)**2)))) == 0, "symbolic")
row("C3.top", "Corollary 5, abstract", "u_0 = 1/2 and eps_* = 1/2 + 5i/4",
    sp.simplify(val.subs(uu, R(1, 2)) - (R(1, 2) + R(5, 4) * I)) == 0 and sp.re(E2) / (sp.re(E2) - sp.re(E1)) == R(1, 2), "exact")
row("C3.bound", "Corollary 5, proof", "the bound is 1 + (3/16)(4/3) = 5/4, and 7/16 < 1/2 < 7/12 = ((2-f)/4,(2-f)/3) at f=1/4",
    1 + R(3, 16) * R(4, 3) == R(5, 4) and F4 * (1 - F4) * 4 / 3 == R(1, 4) and (2 - F4) / 4 == R(7, 16) and (2 - F4) / 3 == R(7, 12), "exact")
seven = [R(1, 4), R(3, 8), R(7, 16), R(7, 12), R(3, 4), R(7, 8), R(11, 12)]
vals = [im.subs(uu, x) for x in seven]
row("C3.seven", "after Corollary 5", "the seven earlier points give at most 81/65, at u=7/16",
    max(vals) == R(81, 65) and vals.index(max(vals)) == 2, "exact: " + ", ".join(str(v) for v in vals))
gen = [(1 - F4) / 3, (1 - F4) / 2, (2 - F4) / 4, (2 - F4) / 3, 1 - F4, 1 - F4 / 2, 1 - F4 / 3]
row("C3.list", "Section 2", "at f=1/4 the known values of u are 1/4, 3/8, 7/16, 7/12, 3/4, 7/8, 11/12", gen == seven, "exact")
# Corollary 5, general form
x1_, x2_, g_, Yr, Yi = sp.symbols("x1 x2 gamma Yr Yi", real=True)
ea, eb = x1_ + I * g_, x2_ + I * g_
epsY = f * ea + (1 - f) * eb - f * (1 - f) * (ea - eb)**2 / (Yr + I * Yi)
row("C3.gen", "Corollary 5, proof", "Im eps_* = gamma + f(1-f)(eps1-eps2)^2 Im Y/|Y|^2 for real f; 2 eps1, 2 eps2 at height 2 gamma; the arc Y at height 3 gamma; u_0",
    sp.simplify(sp.im(sp.expand_complex(epsY.subs(f, sp.Symbol("fr", real=True)))) - (g_ + sp.Symbol("fr", real=True) * (1 - sp.Symbol("fr", real=True)) * (x1_ - x2_)**2 * Yi / (Yr**2 + Yi**2))) == 0
    and sp.im(2 * ea) == 2 * g_ and sp.simplify(sp.im(3 * (uu * ea + (1 - uu) * eb)) - 3 * g_) == 0
    and sp.simplify(sp.solve(sp.re(3 * (uu * ea + (1 - uu) * eb)), uu)[0] - x2_ / (x2_ - x1_)) == 0,
    "symbolic")
# Y on the arc
Yarc = f * (1 - f) * (e1 - e2)**2 / (f * e1 + (1 - f) * e2 - eps_arc)
row("C3.Y", "Corollary 5, proof", "on the arc Y = 3(u e1 + (1-u) e2)", zero(Yarc - 3 * (u * e1 + (1 - u) * e2)), "symbolic")
# the lens of the example lies below Im = 5/4 (both the old second arc and the doubly coated spheres)
def Cn(n, k, q, t):
    return q + n * t * q * (k - q) / (n * q + (1 - t) * (k - q))
e1n, e2n, fn = -1 + 1j, 1 + 1j, 0.25
bs = np.linspace(fn, 1, 20001)
dcs1 = Cn(3, Cn(3, e2n, e1n, 1 - fn / bs), e2n, bs)
bs2 = np.linspace(1 - fn, 1, 20001)
dcs2 = Cn(3, Cn(3, e1n, e2n, 1 - (1 - fn) / bs2), e1n, bs2)
u1 = np.linspace(2 * (1 - fn) / 3, 1 - 2 * fn / 3, 20001)
old = 1 / (fn / e1n + (1 - fn) / e2n - 2 * fn * (1 - fn) * (1 / e1n - 1 / e2n)**2 / (3 * (u1 / e1n + (1 - u1) / e2n)))
row("C3.lens", "Corollary 5, Figure 3", "the other arcs of the lens stay at or below Im = 6/5 < 5/4 in the example",
    max(dcs1.imag.max(), dcs2.imag.max(), old.imag.max()) <= 1.2 + 1e-9,
    "numerical: max Im on doubly coated spheres %.6f, %.6f, on the old arc (8) %.6f" % (dcs1.imag.max(), dcs2.imag.max(), old.imag.max()))

# one laminate with more than one pole, of the kind of Kern, Miller and Milton's Eq. (30), above 81/65
def lam_e(M, N, j, t):
    return [sp.nsimplify(t * M[k_] + (1 - t) * N[k_]) if k_ != j else sp.nsimplify(1 / (t / M[k_] + (1 - t) / N[k_])) for k_ in range(3)]
fa_, t_, fq_ = R(131, 1000), R(351, 500), R(1, 4)
fb_ = (fq_ - t_ * fa_) / (1 - t_)
C2e = lambda k_, q_, th_: q_ + 2 * th_ * q_ * (k_ - q_) / (2 * q_ + (1 - th_) * (k_ - q_))
ccp, cca = C2e(E1, E2, fa_), fa_ * E1 + (1 - fa_) * E2
Ablk = [cca, ccp, ccp]                      # coated cylinders, material 1 in the core, axes along x1
Bblk = lam_e([E1] * 3, [E2] * 3, 2, fb_)    # simple laminate, layers normal to x3
Mm = lam_e(Ablk, Bblk, 0, t_)               # layers normal to x1
Uu = lam_e(Mm, [Mm[1], Mm[0], Mm[2]], 2, R(1, 2))
Tt, Nn = Uu[0], Uu[2]
Ee = lam_e([Nn, Tt, Tt], [Tt, Nn, Tt], 2, R(1, 3))
Ff = [sp.simplify(x) for x in lam_e(Ee, [Ee[0], Ee[2], Ee[1]], 0, R(1, 2))]
imF = sp.im(Ff[0])
row("C3.inside", "after Corollary 5", "coated cylinders along e1 (core fraction 131/1000), laminated normal to e1 in the share 351/500 with a simple laminate normal to e3, then made isotropic in three steps: fraction 1/4, Im eps_* is about 1.24648 and exceeds 81/65",
    sp.simplify(Ff[0] - Ff[1]) == 0 and sp.simplify(Ff[0] - Ff[2]) == 0 and sp.simplify(t_ * fa_ + (1 - t_) * fb_ - fq_) == 0
    and imF > R(81, 65) and abs(float(imF) - 1.24648) < 5e-6 and imF < R(5, 4),
    "exact rational arithmetic: cylinder fraction 131/1000, share 351/500, Im = %.7f" % float(imF))
row("C3.81", "after Corollary 5", "81/65 is about 1.24615", abs(float(R(81, 65)) - 1.24615) < 5e-6, "exact")

# ---------------------------------------------------------------- Section 3
n, rho, p, q, b = sp.symbols("n rho p q b")
a = (1 - rho) / n
m = (1 - b) / n


def Cs(n_, k_, q_, t_):
    return q_ + n_ * t_ * q_ * (k_ - q_) / (n_ * q_ + (1 - t_) * (k_ - q_))


lmb = (p - q) / (p - a * (p - q))
k = p * (1 - rho * lmb)
beta = -(k - q) / (q + m * (k - q))
Aa = 1 + beta * m
row("T4.k", "Theorem 6, proof", "k = p(1 - rho lambda) = C_n(q,p,rho)", zero(k - Cs(n, q, p, rho)), "symbolic")
row("T4.k7", "Theorem 6, proof, (7)", "k = (n-1)a/(1-a) p + rho/(1-a) ((1-a)/q + a/p)^(-1)",
    zero(k - ((n - 1) * a / (1 - a) * p + rho / (1 - a) / ((1 - a) / q + a / p))), "symbolic")
row("T4.div", "Theorem 6, proof", "q beta + (k-q)(1 + beta m) = 0", zero(q * beta + (k - q) * (1 + beta * m)), "symbolic")
row("T4.U", "Theorem 6, proof", "in U: k + p lambda rho = p", zero(k + p * lmb * rho - p), "symbolic")
row("T4.K", "Theorem 6, proof", "in K: k - (n-1) a p lambda = q(1 + a lambda)", zero(k - (n - 1) * a * p * lmb - q * (1 + a * lmb)), "symbolic")
row("T4.mean", "Theorem 6, proof", "q + (k-q) A b = C_n(k,q,b), A = q/(q+m(k-q))",
    zero(q + (k - q) * Aa * b - Cs(n, k, q, b)) and zero(Aa - q / (q + m * (k - q))), "symbolic")
row("T4.den", "Theorem 6, proof", "p - a(p-q) = (1-a)p + aq and q + m(k-q) = (1-m)q + mk",
    zero(p - a * (p - q) - ((1 - a) * p + a * q)) and zero(q + m * (k - q) - ((1 - m) * q + m * k)), "symbolic")
rngh = np.random.default_rng(5)
okh = True
for _ in range(20000):
    nn_h = int(rngh.integers(2, 6)); rh_h = rngh.uniform(0.001, 0.999); b_h = rngh.uniform(0.001, 0.999)
    a_h = (1 - rh_h) / nn_h; m_h = (1 - b_h) / nn_h
    ph0 = rngh.uniform(0, 2 * np.pi)
    p_h = rngh.uniform(0.01, 10) * np.exp(1j * (ph0 + rngh.uniform(-np.pi / 2, np.pi / 2) * 0.999))
    q_h = rngh.uniform(0.01, 10) * np.exp(1j * (ph0 + rngh.uniform(-np.pi / 2, np.pi / 2) * 0.999))
    k_h = (nn_h - 1) * a_h / (1 - a_h) * p_h + rh_h / (1 - a_h) / ((1 - a_h) / q_h + a_h / p_h)
    okh &= (k_h * np.exp(-1j * ph0)).real > 0 and abs((1 - a_h) * p_h + a_h * q_h) > 0 and abs((1 - m_h) * q_h + m_h * k_h) > 0
row("T4.half", "Theorem 6, proof", "k lies in every open half-plane through 0 that contains p and q", bool(okh), "20000 random pairs, dimensions and volumes")
ff_, bb_ = sp.symbols("ff bb")
row("T4.vol", "Theorem 6, proof", "rho + n a = 1 and rho b = b - f for rho = 1 - f/b",
    zero(rho + n * a - 1) and zero((1 - ff_ / bb_) * bb_ - (bb_ - ff_)), "symbolic")
# coated ball formula (3): the potentials A x1 in the core and (B + D |x|^-n) x1 in the coating, outer radius 1
nn_c, th_c, kq, qq = sp.symbols("n theta k q", positive=True)
Ac, Bc, Dc = sp.symbols("Ac Bc Dc")
solc = sp.solve([Ac - (Bc + Dc / th_c), kq * Ac - qq * (Bc + (1 - nn_c) * Dc / th_c), Bc + Dc - 1], [Ac, Bc, Dc], dict=True)[0]
row("S3.coat", "Section 3, (3)", "the coated ball responds like C_n(k,q,theta), every n",
    zero(qq * (solc[Bc] + (1 - nn_c) * solc[Dc]) - Cs(nn_c, kq, qq, th_c)), "symbolic radial solution with n a symbol (x1 |x|^-n is harmonic)")

# Lemma 8
cL = n * b / (1 - b)
row("L6.vol", "Lemma 8, proof", "-n|C| + c(1-|C|) = 0 with c = nb/(1-b) gives |C| = b", zero(-n * b + cL * (1 - b)), "symbolic")
row("L6.u", "Lemma 8, proof", "u = -(1-b)/n v has Laplacian 1-b in O and -b outside", zero(-(1 - b) / n * (-n) - (1 - b)) and zero(-(1 - b) / n * cL + b), "symbolic")

# Lemma 9: constants
okk = True
worst = 1e9
rng = np.random.default_rng(1)
for _ in range(200000):
    nn = int(rng.integers(2, 7))
    rh = rng.uniform(1e-4, 1 - 1e-4)
    aa = (1 - rh) / nn
    th = rh / 12
    sg = th / 3
    eta = aa * th**2 / 2
    kap = (1 + math.log(2 / rh)) / (2 * nn)
    tau = th * math.sqrt(rh * aa / (72 * kap))
    okk &= 2 * sg / (1 - sg) < th
    okk &= aa * th**2 <= rh * (1 - th)**2
    okk &= abs(eta / sg - rh * aa / 8) < 1e-15
    okk &= abs(kap * tau**2 - rh * aa * sg**2 / 8) < 1e-18
    okk &= eta - kap * tau**2 > 0
    okk &= abs(aa + rh / nn - 1 / nn) < 1e-15 and rh / (2 * nn) + aa <= 1 / nn + 1e-15
    okk &= (4 / 3) / (1 + th) > 1 and (5 / 3) / (1 - th) < 2
    okk &= aa / 2 + rh / (4 * nn) <= 1 / (2 * nn) + 1e-15 and 1 / (2 * nn) <= kap
    di = rng.uniform(0.01, 1)
    s_ = tau * di

    def Phi(r):
        if r <= s_:
            return -aa / 2 * r * r
        if nn == 2:
            integ = (rh * (r * r - s_ * s_) / 2 - s_ * s_ * math.log(r / s_)) / nn
        else:
            integ = (rh * (r * r - s_ * s_) / 2 - s_**nn * (r**(2 - nn) - s_**(2 - nn)) / (2 - nn)) / nn
        return -aa / 2 * s_ * s_ + integ

    r = s_ * math.exp(rng.uniform(-3, 8))
    okk &= Phi(r) >= rh / (4 * nn) * r * r - kap * s_ * s_ - 1e-15
    okk &= Phi(r) >= -aa / 2 * r * r - 1e-15
    t = math.exp(rng.uniform(-5, 5))
    okk &= math.log(t) <= rh / 4 * t * t + 0.5 * math.log(2 / rh) + 1e-12
    dj = rng.uniform(0.01, 1)
    L = max(sg * (di + dj), abs(di - dj)) * rng.uniform(1, 3)
    x = rng.uniform(-2 * L, 3 * L)
    Wi = eta * di**2 + Phi(abs(x))
    Qj = eta * dj**2 - aa / 2 * (x - L)**2
    okk &= Wi >= Qj - 1e-15 and Wi >= -1e-15
    worst = min(worst, (Wi - max(Qj, 0.0)) / di**2)
row("L7.const", "Lemma 9, proof", "all inequalities between theta, sigma, eta, kappa, tau; (5), also for r below r_0; W_i >= Q_j, 0; the numbers 4/3, 5/3 and 2 of Step 6",
    bool(okk), "200000 random (n, rho, depths, distances); least margin of W_i over the obstacle %.1e d_i^2" % worst)
rr_, ss_, nn_ = sp.symbols("r s n", positive=True)
row("L7.lap", "Lemma 9, Step 5", "radial Laplacian of Phi is rho outside the ball and -na inside; derivative of Phi + a r^2/2 is (r - s^n r^(1-n))/n",
    zero(sp.diff(rr_**(nn_ - 1) * (rho * rr_ - ss_**nn_ * rr_**(1 - nn_)) / nn_, rr_) / rr_**(nn_ - 1) - rho)
    and zero((rho * rr_ - ss_**nn_ * rr_**(1 - nn_)) / nn_ + (1 - rho) / nn_ * rr_ - (rr_ - ss_**nn_ * rr_**(1 - nn_)) / nn_), "symbolic")
mu1, mu2, Ls, xs = sp.symbols("mu1 mu2 L x", positive=True)
xm = sp.solve(sp.diff(mu1 / 2 * xs**2 + mu2 / 2 * (xs - Ls)**2, xs), xs)[0]
row("L7.min", "Lemma 9, Step 5", "min over x of (mu1/2)|x-x_i|^2 + (mu2/2)|x-x_j|^2 is mu1 mu2 L^2 / (2(mu1+mu2))",
    zero((mu1 / 2 * xs**2 + mu2 / 2 * (xs - Ls)**2).subs(xs, xm) - mu1 * mu2 * Ls**2 / (2 * (mu1 + mu2))), "symbolic")

# Proposition 10
pp, qq = -15 + I, 1 + I
c0 = sp.simplify((pp + qq) / (pp - qq))
row("P8.c0", "Proposition 10, proof", "c_0 = (p+q)/(p-q) = (7-i)/8", sp.simplify(c0 - (7 - I) / 8) == 0, "exact")
phi, psi_, k1, k2 = sp.symbols("phi psi k1 k2")
Eh = [phi * k1, phi * k2]
Jh = [-psi_ * k2, psi_ * k1]
qs = sp.symbols("qs")
al = [(Jh[i] / qs + Eh[i]) / 2 for i in range(2)]
vv = [(Jh[i] / qs - Eh[i]) / 2 for i in range(2)]
plus = lambda X: X[0] - I * X[1]
minus = lambda X: X[0] + I * X[1]
kp, km = k1 - I * k2, k1 + I * k2
row("P8.fourier", "Proposition 10, proof", "alpha_+ = -(k_+/k_-) v_-  and  v_+ = -(k_+/k_-) alpha_-  at each frequency",
    zero(plus(al) + kp / km * minus(vv)) and zero(plus(vv) + kp / km * minus(al)), "symbolic")
X1, X2 = sp.symbols("X1 X2", positive=True)
Bn = c0 * X1 - sp.conjugate(c0) * X2
row("P8.quarter", "Proposition 10, proof", "Re(B)/7 - Im(B) = |v_+|^2/4 for B = c_0|v_+|^2 - conj(c_0)|v_-|^2",
    sp.simplify(sp.re(Bn) / 7 - sp.im(Bn) - X1 / 4) == 0, "symbolic")
mr, mi, dr, di_ = sp.symbols("mr mi dr di", real=True)
mu = mr + I * mi
dl = dr + I * di_
alp, vp, alm, vm = mu / qq + 1, mu / qq - 1, dl / qq, dl / qq
Bv = sp.conjugate(vp) * alp - sp.conjugate(alm) * vm
lhs = sp.re(Bv) / 7 - sp.im(Bv) - sp.Abs(vp)**2
rhs = R(3, 7) * (R(25, 9) - (mr**2 + (mi - R(7, 3))**2) - (dr**2 + di_**2) / 6)
row("P8.disc", "Proposition 10, proof", "the left side of (8) is (3/7)(25/9 - |mu - 7i/3|^2 - |delta|^2/6)",
    sp.simplify(sp.expand(lhs - rhs)) == 0, "symbolic")
row("P8.top", "Proposition 10", "the disc has centre 7i/3, radius 5/3, top 4i", R(7, 3) + R(5, 3) == 4 and R(5, 3)**2 == R(25, 9), "exact")
kk = sp.simplify(Cs(2, qq, pp, R(15, 32)))
row("P8.k", "Proposition 10, proof", "C_2(q,p,15/32) = (-1701+475i)/373", sp.simplify(kk - (-1701 + 475 * I) / 373) == 0, "exact")
row("P8.4i", "Proposition 10, Figure 1", "C_2(C_2(q,p,15/32),q,8/17) = 4i, and 1 - (1/4)/(8/17) = 15/32",
    sp.simplify(Cs(2, kk, qq, R(8, 17)) - 4 * I) == 0 and 1 - R(1, 4) / R(8, 17) == R(15, 32), "exact")
row("P8.loss", "after Proposition 10", "each material alone has loss 1", sp.im(pp) == 1 and sp.im(qq) == 1, "exact")
e_c = [sp.Integer(1), I]
Z11, Z12, Z22 = sp.symbols("Z11 Z12 Z22")
Ze = [Z11 * e_c[0] + Z12 * e_c[1], Z12 * e_c[0] + Z22 * e_c[1]]
row("P8.load", "Proposition 10, proof", "for e=(1,i): e_+=2, e_-=0, (eps e)_+ = tr eps, (eps e)_- = eps11 - eps22 + 2i eps12",
    plus(e_c) == 2 and sp.expand(minus(e_c)) == 0 and zero(plus(Ze) - (Z11 + Z22)) and zero(minus(Ze) - (Z11 - Z22 + 2 * I * Z12)), "symbolic")

# Theorem 11
bb = sp.symbols("b")
row("T9.lap", "Theorem 11, Step 1", "Laplacian of Theta outside the body: (1-b)/2 (2b/(1-b) + 2) = 1",
    zero((1 - bb) / 2 * (2 * bb / (1 - bb) + 2) - 1), "symbolic")
ph = sp.symbols("ph", real=True)
nu = [sp.cos(ph), sp.sin(ph)]
Hxx, Hxy, Hyy = nu[0]**2, nu[0] * nu[1], nu[1]**2
om = Hxx - Hyy - 2 * I * Hxy
tt = I * (nu[0] + I * nu[1])
row("T9.bdry", "Theorem 11, Step 2", "D^2 Theta = nu x nu gives omega = 4 d^2 Theta = -conj(t)^2",
    sp.simplify(sp.expand_complex(om + sp.conjugate(tt)**2)) == 0, "symbolic")
kap_, lam_, rho_ = sp.symbols("kappa lambda rho", positive=True)
tb = sp.symbols("tb")  # conj(t), with t*tb = 1
omg = -tb**2
dom_ds = -2 * tb * (-I * kap_ * tb)
omp = dom_ds * tb  # omega' = (d omega/ds)/t = (d omega/ds) conj(t)
gp, gpp, T11, T12, T22, T112, T122 = sp.symbols("gp gpp T11 T12 T22 T112 T122")
solT = sp.solve([T11 + gp * T12, T12 + gp * T22, T11 + T22 - 1], [T11, T12, T22], dict=True)[0]
xq = sp.symbols("xq")
gfun = sp.Function("g")(xq)
d12 = sp.diff(-sp.diff(gfun, xq) / (1 + sp.diff(gfun, xq)**2), xq).subs(sp.Derivative(gfun, (xq, 2)), gpp).subs(sp.Derivative(gfun, xq), 0)
row("T9.jet", "Theorem 11, Step 1", "on the boundary D^2 Theta = nu x nu, d1 d2 Theta = -g'/(1+g'^2), and d2 d1^2 Theta = -g''(0) where g'(0)=0",
    zero(solT[T12] + gp / (1 + gp**2)) and zero(solT[T22] - 1 / (1 + gp**2)) and zero(solT[T11] - gp**2 / (1 + gp**2)) and zero(d12 + gpp), "symbolic")
row("T9.9", "Theorem 11, (9)", "omega^3 = -conj(t)^6 and omega'^2 = -4 kappa^2 conj(t)^6", zero(omg**3 + tb**6) and zero(omp**2 + 4 * kap_**2 * tb**6), "symbolic")
om2 = -tb**2 / rho_
row("T9.wind", "Theorem 11, Step 2", "omega' = 2 i kappa conj(t)^3 on the boundary, so omega winds twice and omega' three times when conj(t) winds once",
    zero(omp - 2 * I * kap_ * tb**3) and zero(omg + tb**2), "symbolic")
row("T9.step5", "Theorem 11, Step 5", "(i lambda omega/t)^2 = -lambda^2 omega^2 conj(t)^2 = lambda^2 rho omega^3 when omega = -conj(t)^2/rho",
    zero((I * lam_ * om2 * tb)**2 - lam_**2 * rho_ * om2**3), "symbolic")
okr = True
rng2 = np.random.default_rng(2)
for _ in range(2000):
    zs = rng2.uniform(0, 0.95, 3) * np.exp(1j * rng2.uniform(0, 2 * np.pi, 3))
    w_ = np.exp(1j * rng2.uniform(0, 2 * np.pi))
    Pi = np.prod([(w_ - zi) * (1 - np.conj(zi) * w_) for zi in zs])
    okr &= abs(Pi - w_**3 * np.prod(np.abs(1 - np.conj(zs) * w_)**2)) < 1e-12
row("T9.Pi", "Theorem 11, Step 3", "on |zeta|=1: Pi(zeta) = zeta^3 prod |1 - conj(zeta_i) zeta|^2", bool(okr), "2000 random cases")
xi_w, xi_rho = sp.symbols("xiw xirho")
row("T9.Xi", "Theorem 11, Step 4", "Laplacian of Xi is 1 - 1_K: rho - 1_K + (1-rho) + rho*0 in O, 0 + (1-rho) + rho*1 outside; Hessian 0 in K",
    zero(xi_rho - 1 + (1 - xi_rho)) and zero((1 - xi_rho) + xi_rho - 1) and zero(-(1 - xi_rho) / 2 + (1 - xi_rho) / 2), "symbolic")

# ---------------------------------------------------------------- Section 4: the Lean statements are printed verbatim
here = pathlib.Path(__file__).resolve().parent
# paper.tex sits beside checks/, or one level up when the checks travel as ancillary files
tex = next(p for p in (here.parent / "paper.tex", here.parent.parent / "paper.tex") if p.exists()).read_text()
blocks = []
pos = 0
while True:
    i = tex.find("\\begin{lean}", pos)
    if i < 0:
        break
    j = tex.find("\\end{lean}", i)
    blocks.append(tex[i + len("\\begin{lean}"):j])
    pos = j
# The Lean statement files: beside the paper (anc/Milton), beside the checks when both travel as
# ancillary files (Milton), or, in the repository, the project's own Milton/ at the root, two folders up.
frozen = next((p for p in (here.parent / "anc" / "Milton", here.parent / "Milton", here.parent.parent.parent / "Milton") if (p / "Targets").is_dir()), here.parent / "anc" / "Milton")
src = "\n".join(pth.read_text() for sub in ("Targets", "Defs") for pth in sorted((frozen / sub).glob("*.lean")))
norm = lambda t: " ".join(t.split())
defs = []
for blk in blocks:
    cur = []
    for line in blk.strip("\n").split("\n"):
        if line.startswith("def ") and cur:
            defs.append("\n".join(cur)); cur = []
        if line.strip():
            cur.append(line)
    if cur:
        defs.append("\n".join(cur))
missing = [d.split("\n")[0] for d in defs if norm(d) not in norm(src)]
row("S4.lean", "Section 4", "each printed Lean definition (%d of them) is word for word in the frozen statement files" % len(defs),
    len(defs) > 0 and not missing, "text comparison with the Lean statement files, Milton/Targets and Milton/Defs" + ("; missing: " + "; ".join(missing) if missing else ""))

# ---------------------------------------------------------------- figures: the records written by their builds
import json
ra = json.loads((here.parent / "fig" / "arc" / "record.json").read_text())
us = [d["u"] for d in ra["earlier_points"]]
ok_arc = us == ["1/4", "3/8", "7/16", "7/12", "3/4", "7/8", "11/12"]
for d in ra["earlier_points"]:
    val_d = complex(sp.N(E2 * K(F4, sp.Rational(d["u"]), E1 / E2)))
    ok_arc &= abs(val_d - complex(d["eps"][0], d["eps"][1])) < 1e-9
ok_arc &= ra["new_stretch"]["u_open_interval"] == ["7/16", "7/12"] and ra["upper_arc"]["Im_max"]["value"] == "5/4" and ra["upper_arc"]["Im_max"]["at_u"] == "1/2"
cs = ra["continued_stretch"]
r14f = (83 - 481**0.5) / 144
zc = complex(sp.N(E1 / E2)); e2c = complex(sp.N(E2))
val_r = e2c * (1 + 0.25 * (zc - 1) - 0.25 * 0.75 * (zc - 1)**2 / (3 * (1 + r14f * (zc - 1))))
ok_arc &= abs(val_r - complex(cs["end_point"]["eps"][0], cs["end_point"]["eps"][1])) < 1e-9
ok_arc &= abs(cs["u_from"]["decimal"] - r14f) < 1e-9 and cs["u_to"] == "7/16"
row("F3", "Figure 3", "the seven dots, the ends of the vermilion stretch (u = r_0(1/4) and 7/12) and the top are the values of (1) at f=1/4 for the example", ok_arc, "fig/arc/record.json against the formula")
ri = json.loads((here.parent / "fig" / "inclusion" / "record.json").read_text())
areaU = ri["areas"]["inclusion_U"]
ok_inc = abs(ri["outer_body"]["area"] - 8 / 17) < 1e-9 and abs(areaU["from_outlines"] - 0.25) < 2e-3 and abs(areaU["from_outlines_and_raster"] - 0.25) < 2e-3
ok_inc &= ri["checks"]["w_outside_O"]["nodes_with_w_positive_outside_O"] == 0 and ri["figure_H"]["lens"]["magnification"] == 16
ok_inc &= ri["constants"]["b"] == "8/17" and ri["constants"]["rho"] == "15/32"
row("F1", "Figure 1", "outer body of area 8/17, computed inclusion of area 1/4 to within 0.002, w = 0 outside the body, lens 16 times",
    ok_inc, "fig/inclusion/record.json: areas %.4f and %.4f by two counts (rebuild: fig/inclusion/make.sh)" % (areaU["from_outlines"], areaU["from_outlines_and_raster"]))
ok_w = abs(ri["figure_W"]["boundary_point"] - ri["outer_body"]["r_diagonal"]) < 1e-12 and "square root" in ri["figure_W"]["vertical_scale"]
row("F4", "Figure 4", "the line is the diagonal of the body, out to its boundary point, heights are square roots", ok_w, "fig/inclusion/record.json")

# ---------------------------------------------------------------- table
out = ["# From each printed number to its check", "",
       "Produced by checks/check.py (run checks/run.sh). One row per number or formula printed in paper.tex.", "",
       "| id | where in the paper | what is printed | result | how it is checked |", "|---|---|---|---|---|"]
for r_ in ROWS:
    out.append("| " + " | ".join(str(x).replace("|", "\\|") for x in r_) + " |")
(here / "TABLE.md").write_text("\n".join(out) + "\n")
for r_ in ROWS:
    print("%-11s %-5s %s" % (r_[0], r_[3], r_[2]))
print("\n%d checks, %d failed%s" % (len(ROWS), len(FAIL), (": " + ", ".join(FAIL)) if FAIL else ""))
sys.exit(1 if FAIL else 0)
