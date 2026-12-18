#!/usr/bin/env python3
"""Recompute every number printed in paper.tex that a reader can recompute.

Run:  checks/run.sh        (prints one line per check, exits 1 on any failure)
Each check also asserts that the literal it guards still stands in paper.tex,
so the table in checks/TABLE.md cannot go stale without this script failing.
"""
import sys, pathlib
import sympy as sp
from sympy import Rational as Q, I, sqrt, simplify, symbols, im, re, expand, factor, cancel

ROOT = pathlib.Path(__file__).resolve().parent.parent
# paper.tex sits beside checks/, or one level up when the checks travel as ancillary files
TEX = next(p for p in (ROOT / "paper.tex", ROOT.parent / "paper.tex") if p.exists()).read_text()
results = []

def check(cid, what, ok, literals=()):
    missing = [s for s in literals if s not in TEX]
    good = bool(ok) and not missing
    results.append((cid, good))
    note = "" if not missing else "   [literal not found in paper.tex: %s]" % missing
    print(("PASS" if good else "FAIL"), cid, what + note)

z, x, u, f = symbols("z x u f")

# ---------------------------------------------------------------- the cell S_4
area = Q(2,5)*Q(4,5) + Q(3,5)*Q(1,5)
check("cell-area", "|S_4| = 11/25", area == Q(11,25), [r"|S_4|=\tfrac{11}{25}"])

# column and row averages on the four rectangles (Problem 5)
ok = True; vals_Y = set(); vals_Z = set()
for left in (True, False):            # x1 < 2/5 ?
    for low in (True, False):         # x2 < 1/5 ?
        chi = 1 if (left != low) else 0
        col = Q(4,5) if left else Q(1,5)      # average of chi along the column through the point
        row = Q(3,5) if low else Q(2,5)       # average of chi along the row through the point
        Y = 25*(col - Q(11,25)); Z = 25*(row - Q(11,25))
        vals_Y.add(Y); vals_Z.add(Z)
        ok &= (Y + 3*Z - 6 == 0) if chi else (Y - 3*Z + 3 == 0)
check("p5-relations", "Y+3Z-6=0 on S_4, Y-3Z+3=0 off it; Y in {9,-6}, Z in {-1,4}",
      ok and vals_Y == {9, -6} and vals_Z == {-1, 4},
      [r"Y+3Z-6=0", r"Y-3Z+3=0", r"$9$ or $-6$ and $-1$ or $4$"])
check("p5-residual", "the constant of [A]: 25/(44^2+28^2+18*625/4) = 10/2213 > 1/225",
      Q(25) / (44**2 + 28**2 + Q(18*625, 4)) == Q(10, 2213) and Q(10, 2213) > Q(1, 225), [r"$1/225$"])
n1, n2, Lam = symbols("n1 n2 Lambda", positive=True)
wgt = lambda vn2, s_: vn2/(1 + 2*s_*n1*n2)          # weight of a direction n in the moments, (v.n)^2/(1+2 s n1 n2)
alpha = 1/(1 + 4*Lam**2*n1**2*n2**2)
check("p5-weights", "at s = i Lambda the real part of the weight is (v.n)^2/(1+4 Lambda^2 n1^2 n2^2); p + r = 1/(1+4 Lambda^2 n1^2 n2^2) <= 1 on the unit circle, tending to 0 on an oblique normal; p = 1 at e1, r = 1 at e2",
      simplify(re(wgt(n1**2, I*Lam)) - n1**2*alpha) == 0 and simplify(re(wgt(n2**2, I*Lam)) - n2**2*alpha) == 0
      and simplify(((n1**2 + n2**2)*alpha).subs(n2, sqrt(1 - n1**2)) - alpha.subs(n2, sqrt(1 - n1**2))) == 0
      and all(0 < alpha.subs({n1: sp.cos(th), n2: sp.sin(th), Lam: L_}) <= 1 for th in (Q(1,10), Q(1,2), 1, Q(3,2)) for L_ in (1, 10, 1000))
      and sp.limit(alpha.subs({n1: sp.cos(Q(1,2)), n2: sp.sin(Q(1,2))}), Lam, sp.oo) == 0
      and (n1**2*alpha).subs({n1: 1, n2: 0}) == 1 and (n2**2*alpha).subs({n1: 0, n2: 1}) == 1,
      [r"p(n)=\frac{n_1^2}{1+4\Lambda^2n_1^2n_2^2}", r"r(n)=\frac{n_2^2}{1+4\Lambda^2n_1^2n_2^2}"])

# ---------------------------------------------------------------- Problems 1 and 2
t = Q(1, 10**8)
check("p2-distance", "margins of [A]: (5.5e-7 - 4.1e-8) t^3 > 5e-31 at t = 1e-8",
      (Q(55, 10**8) - Q(41, 10**9)) * t**3 > Q(5, 10**31), [r"5\cdot10^{-31}", r"M=10^{20}", r"t=10^{-8}"])
check("p2-free", "second pair of [A]: (5.5e-7 - 4.1e-8) t^3 - 4/M = 5.09e-31 - 4e-40 at M = 1e40, and divided by 1 + t it exceeds 5e-31",
      (Q(55, 10**8) - Q(41, 10**9)) * t**3 - 4/Q(10**40) == Q(509, 10**33) - Q(4, 10**40)
      and (Q(509, 10**33) - Q(4, 10**40))/(1 + t) > Q(5, 10**31), [r"M\ge10^{40}", r"L_1+e_2\otimes e_2+e_3\otimes e_3"])
Mbig = Q(10**20)
check("p2-margins", "estimates of [A]: 1/(225*7500) - 4t > 5.5e-7 for laminates, 18750/(7500 sqrt(M)) + 4t < 4.1e-8 for the cell",
      Q(1, 225*7500) - 4*t > Q(55, 10**8) and Q(18750, 7500)/sqrt(Mbig) + 4*t < Q(41, 10**9),
      [r"5.5\cdot10^{-7}", r"4.1\cdot10^{-8}"])
check("p1-gap", "margins of [A]: (5.5e-7 - 6.1e-8) t^3 > 4.8e-31 at t = 1e-8",
      (Q(55, 10**8) - Q(61, 10**9)) * t**3 > Q(48, 10**32), [r"4.8\cdot10^{-31}"])
# the displayed wells: W_i(F) = F'.L_i F' + F''.L_i^d F'' + i k with L^d = J L^{-1} J^T, J a quarter turn of each column
Ms, ts = symbols("M t", positive=True)
F11, F21, F12, F22, F13, F23, F14, F24 = symbols("F11 F21 F12 F22 F13 F23 F14 F24")
L0 = sp.diag(1, Ms, Ms, 1)
L1 = L0 + ts*(sp.Matrix(4, 4, lambda i, j: 1 if (i, j) in ((0, 3), (3, 0)) else 0))
Jq = sp.Matrix([[0, -1], [1, 0]]); Jc = sp.diag(Jq, Jq)
dual = lambda L: Jc*L.inv()*Jc.T
Fp = sp.Matrix([F11, F21, F12, F22]); Fpp = sp.Matrix([F13, F23, F14, F24])
W = lambda L: (Fp.T*L*Fp)[0] + (Fpp.T*dual(L)*Fpp)[0]
W0 = F11**2 + F22**2 + Ms*(F21**2 + F12**2) + F23**2 + F14**2 + (F13**2 + F24**2)/Ms
W1 = W0 + 2*ts*F11*F22 + (ts**2*(F23**2 + F14**2) + 2*ts*F23*F14)/(1 - ts**2)
check("p1-wells", "the displayed wells are the pair of Problem 2 on the first two columns and its dual on the last two",
      simplify(W(L0) - W0) == 0 and simplify(W(L1) - W1) == 0,
      [r"L_0=\operatorname{diag}(1,M,M,1)", r"W_0(F)=F_{11}^2+F_{22}^2+M\,(F_{21}^2+F_{12}^2)+F_{23}^2+F_{14}^2+\frac{F_{13}^2+F_{24}^2}{M}"])

# ---------------------------------------------------------------- Problem 3
gm = (4*z + 2)/(z + 5)            # coated spheres, phase z in the core, f = 1/2
gp = 2*z*(z + 2)/(5*z + 1)        # phase z in the coating
def C3(core, coat, th):           # coated sphere, core share th
    return coat + 3*th*coat*(core - coat)/(3*coat + (1 - th)*(core - coat))
check("p3-coated", "the two coated-sphere laws at f = 1/2",
      simplify(C3(z, 1, Q(1,2)) - gm) == 0 and simplify(C3(1, z, Q(1,2)) - gp) == 0)
s0 = (gm + gp)/2
d1 = sp.diff(s0, z).subs(z, 1); d2 = sp.diff(s0, z, 2).subs(z, 1)
check("p3-conditions-39-311", "s0(1)=1, s0'(1)=f=1/2, s0''(1)=-2f(1-f)/3=-1/6",
      s0.subs(z, 1) == 1 and d1 == Q(1,2) and d2 == -Q(1,6))
a, b = symbols("a b", real=True)
zz = a + I*b
im_gm = simplify(im(expand(gm.subs(z, zz))) - 18*b/((a + 5)**2 + b**2))
im_gp = simplify(im(expand(gp.subs(z, zz))) - (Q(2,5)*b + Q(18,5)*b/((5*a + 1)**2 + 25*b**2)))
check("p3-condition-38", "Im g-(z) = 18 Im z/|z+5|^2 and Im g+(z) = (2/5) Im z + (18/5) Im z/|5z+1|^2, both >= 0 in the upper half plane",
      im_gm == 0 and im_gp == 0)
Phi = lambda s, w: s.subs(z, w)*s.subs(z, 1/w) + (s.subs(z, w) + w*s.subs(z, 1/w))/(1 + w) - 2
check("p3-condition-312", "Phi_x(s0) = (x-1)^6/(x (x+5)^2 (5x+1)^2) >= 0 for x > 0",
      simplify(Phi(s0, x) - (x - 1)**6/(x*(x + 5)**2*(5*x + 1)**2)) == 0)
val = simplify(s0.subs(z, I))
c = -(1 + I)/2
dist2 = simplify(abs(val - c)**2)
check("p3-midpoint", "s0(i) = 8(1+i)/13, inside the disk |w+(1+i)/2|^2 < 5/2 by 2/169",
      simplify(val - 8*(1 + I)/13) == 0 and dist2 == Q(5,2) - Q(2,169),
      [r"8(1+i)/13", r"-(1+i)/2", r"\sqrt{5/2}"])
on = lambda w: simplify(abs(sp.nsimplify(w) - c)**2 - Q(5,2)) == 0
check("p3-circle", "both coated-sphere values and both pure phases lie on that circle at z = i",
      on(simplify(gm.subs(z, I))) and on(simplify(gp.subs(z, I))) and on(1) and on(I))
# doubly coated spheres with half the volume in phase z: on the circle
okd = True
for bb in (Q(3,5), Q(2,3), Q(3,4), Q(9,10)):
    r = 1 - Q(1,2)/bb                      # shell of phase z: bb(1-r) = 1/2
    Zs = C3(C3(1, z, r), 1, bb).subs(z, I)
    okd &= simplify(abs(simplify(Zs) - c)**2 - Q(5,2)) == 0
    r2 = (bb - Q(1,2))/bb                  # phase z in core and outer coat: bb*r2 + 1 - bb = 1/2
    Zs2 = C3(C3(z, 1, r2), z, bb).subs(z, I)
    okd &= simplify(abs(simplify(Zs2) - c)**2 - Q(5,2)) == 0
check("p3-doubly-coated", "doubly coated spheres at f = 1/2 lie on the same circle at z = i (the arc of the bound of [kmm])", okd)
# single-pole arc at f = 1/2 lies outside the disk
K = lambda ff, uu, zz_: 1 + ff*(zz_ - 1) - ff*(1 - ff)*(zz_ - 1)**2/(3*(1 + uu*(zz_ - 1)))
def d2(w):
    w = sp.simplify(w - c); return sp.simplify(re(w)**2 + im(w)**2)
oko = all(d2(K(Q(1,2), Q(k, 12), I)) > Q(5,2) for k in range(3, 10))
check("p3-side", "points of the single-pole arc at f = 1/2 are outside the disk, so the bound excludes the inside", oko)

# ---------------------------------------------------------------- Problem 4
check("p4-symmetries", "the cube has 2^3 * 3! = 48 symmetries (signed permutations of the coordinates)",
      2**3 * sp.factorial(3) == 48, [r"the $48$ symmetries of the cube"])

# ---------------------------------------------------------------- Problem 6
def lam(U, V, j, th):             # layers normal to axis j (1,2,3), U in proportion th; diagonal tensors
    out = []
    for ax in range(3):
        if ax == j - 1: out.append(sp.cancel(U[ax]*V[ax]/(th*V[ax] + (1 - th)*U[ax])))
        else:           out.append(sp.cancel(th*U[ax] + (1 - th)*V[ax]))
    return tuple(out)
def swapax(T, a, b):              # the same laminate with the axes a and b exchanged
    T = list(T); T[a - 1], T[b - 1] = T[b - 1], T[a - 1]; return tuple(T)
K = lambda ff, uu, zz_: 1 + ff*(zz_ - 1) - ff*(1 - ff)*(zz_ - 1)**2/(3*(1 + uu*(zz_ - 1)))
def six(ff, uu):
    hh = ff + 3*uu - 1
    shares = [hh, uu/hh, (1 - ff - uu)/uu, ff/(2*(hh - uu)), Q(1,3), Q(1,2)]
    P = (z, z, z); Qm = (1, 1, 1)
    A = lam(P, Qm, 3, shares[0]); B = lam(Qm, A, 1, shares[1]); Cc = lam(B, A, 2, shares[2]); D = lam(Cc, Qm, 3, shares[3])
    Em = lam(swapax(D, 3, 1), swapax(D, 3, 2), 3, shares[4]); F = lam(Em, swapax(Em, 2, 3), 1, shares[5])
    fA = shares[0]; fB = (1 - shares[1])*fA; fC = shares[2]*fB + (1 - shares[2])*fA; fD = shares[3]*fC
    return F, shares, fD
Fs, shs, fracs = six(f, u)
check("p6-stretch", "for symbolic f and u the laminate F has volume fraction f and effective tensor K_f(u,z) I",
      all(simplify(Fs[k] - K(f, u, z)) == 0 for k in range(3)) and simplify(fracs - f) == 0,
      [r"A=[P,Q]_{3,\,h}", r"B=[Q,A]_{1,\,u/h}", r"C=[B,A]_{2,\,(1-f-u)/u}", r"D=[C,Q]_{3,\,f/(2(h-u))}", r"E=[D^{(1)},D^{(2)}]_{3,\,1/3}", r"F=[E,E']_{1,\,1/2}", r"h=f+3u-1"])
oks = True
for ff, uu in ((Q(1,4), Q(1,2)), (Q(1,4), Q(15,32)), (Q(1,2), Q(7,16)), (Q(3,5), Q(19,50)), (Q(1,10), Q(3,5))):
    lo, hi = (2 - ff)/4, min((2 - ff)/3, 1 - ff)
    oks &= lo < uu < hi and all(0 < s_ < 1 for s_ in six(ff, uu)[1])
check("p6-shares", "inside the stretch all six proportions lie in (0,1) (five sample pairs); at f=1/4 the stretch is 7/16 < u < 7/12",
      oks and (2 - Q(1,4))/4 == Q(7,16) and min((2 - Q(1,4))/3, 1 - Q(1,4)) == Q(7,12), [r"$7/16<u<7/12$"])
F4, _, f4 = six(Q(1,4), Q(1,2))
target = (z**2 + 10*z + 5)/(8*(z + 1))
check("p6-laminate", "at f=1/4, u=1/2: entry (z^2+10z+5)/(8(z+1)), volume fraction 1/4",
      all(simplify(F4[k] - target) == 0 for k in range(3)) and f4 == Q(1,4), [r"(z^2+10z+5)/(8(z+1))"])
mirror = simplify(K(f, u, z) - z*K(1 - f, 1 - u, 1/z))
check("p6-mirror", "K_f(u,z) = z K_{1-f}(1-u,1/z): exchanging the materials gives the second stretch",
      mirror == 0, [r"\max\bigl\{\frac{2-f}3,\,1-f\bigr\}<u<\frac{3-f}4"])
check("p6-arc-ends", "the ends u=(1-f)/3 and u=1-f/3 of the arc are the two coated-sphere laws, for every f",
      simplify(K(f, (1 - f)/3, z) - C3(z, 1, f)) == 0 and simplify(K(f, 1 - f/3, z) - C3(1, z, 1 - f)) == 0,
      [r"\frac{1-f}{3}\le u\le1-\frac f3"])
known = lambda ff: [(1 - ff)/3, (1 - ff)/2, (2 - ff)/4, (2 - ff)/3, 1 - ff, (3 - ff)/4, 1 - ff/2, 1 - ff/3]
k4 = known(Q(1,4)); k4.pop(5)      # the sixth needs f >= 1/3
us = [Q(1,4), Q(3,8), Q(7,16), Q(7,12), Q(3,4), Q(7,8), Q(11,12)]
diff = sp.factor(K(Q(1,4), u, z) - K(Q(1,4), Q(1,2), z))
check("p6-known", "the earlier values of u at f=1/4 are 1/4, 3/8, 7/16, 7/12, 3/4, 7/8, 11/12; different u give different functions",
      k4 == us and all(Q(1,4) <= v <= Q(11,12) and v != Q(1,2) for v in us)
      and simplify(diff - (2*u - 1)*(z - 1)**3/(16*(z + 1)*(1 + u*(z - 1)))) == 0,
      [r"the gaps between $u=1/4$, $3/8$ and $r_0(1/4)$ and between $7/12$, $3/4$, $7/8$ and $11/12$"])
r0 = lambda ff: (23 - 9*ff - sqrt(9*ff**2 + 18*ff + 25))/36
fstar = (5 + sqrt(5))/10
ok_r0 = simplify(r0(Q(1,4)) - (83 - sqrt(481))/144) == 0 and abs(float(r0(Q(1,4))) - 0.42409) < 5e-6
ok_r0 &= simplify(r0(fstar) - (1 - fstar)) == 0 and simplify(1 - fstar - (5 - sqrt(5))/10) == 0
ok_r0 &= all(float(r0(ff)) < float(min((2 - ff)/4, 1 - ff)) and float(r0(ff)) > float((1 - ff)/3) for ff in (Q(1,100), Q(1,4), Q(1,2), Q(2,3), Q(7,10), Q(18,25)))
ok_r0 &= Q(3,8) < r0(Q(1,4)) < Q(7,16)
check("p6-interval", "r0(1/4) = (83 - sqrt 481)/144 is about 0.42409, between the known points 3/8 and 7/16; r0(f) < min((2-f)/4, 1-f) for f below (5+sqrt5)/10, where r0 = 1-f; the mirror threshold is (5-sqrt5)/10",
      ok_r0, [r"r_0(f)=\bigl(23-9f-\sqrt{9f^2+18f+25}\bigr)/36", r"(83-\sqrt{481})/144\approx0.42409", r"f<(5+\sqrt5)/10", r"f>(5-\sqrt5)/10"])
ur = symbols("u", real=True)
eps = (1 + I)*K(Q(1,4), ur, I)
imeps = simplify(im(expand(sp.together(eps))))
check("p6-absorption", "Im eps* = 1 + 1/(8[(1-u)^2+u^2]) on the arc at eps1=-1+i, eps2=1+i; eps* = 1/2+5i/4 at u=1/2; 81/65 at u=7/16; 0.3% less",
      simplify(imeps - (1 + 1/(8*((1 - ur)**2 + ur**2)))) == 0
      and simplify(eps.subs(ur, Q(1,2)) - (Q(1,2) + Q(5,4)*I)) == 0
      and imeps.subs(ur, Q(7,16)) == Q(81,65)
      and max(imeps.subs(ur, v) for v in us) == Q(81,65)
      and abs(float(1 - Q(81,65)/Q(5,4)) - 0.003) < 0.0005
      and simplify((-1 + I)/(1 + I) - I) == 0,
      [r"\frac12+\frac54i", r"=81/65$", r"$0.3\%$"])

# ---------------------------------------------------------------- Problem 7
def Cn(n, k, q, th): return q + n*th*q*(k - q)/(n*q + (1 - th)*(k - q))
p_, q_ = -15 + I, 1 + I
rho = 1 - Q(1,4)/Q(8,17)
Z7 = simplify(Cn(2, Cn(2, q_, p_, rho), q_, Q(8,17)))
check("p7-disk", "rho = 1 - f/b = 15/32 at f=1/4, b=8/17; the doubly coated disk has coefficient 4i at p=-15+i, q=1+i; Im p = Im q = 1",
      rho == Q(15,32) and simplify(Z7 - 4*I) == 0 and im(p_) == 1 and im(q_) == 1,
      [r"$p=-15+i$", r"$q=1+i$", r"$b=8/17$", r"$4i\,I$"])
check("p7-coat", "C_3 of the theorem is the coated-sphere formula used for Problem 3",
      simplify(Cn(3, z, 1, f) - C3(z, 1, f)) == 0, [r"\mathcal C_n(k,q,\theta)=q+\frac{n\theta q\,(k-q)}{nq+(1-\theta)(k-q)}"])
check("p7-bound", "the disc |m - 7i/3| <= 5/3 of [D] has largest imaginary part 4",
      Q(7,3) + Q(5,3) == 4, [r"\le4$"])

# ---------------------------------------------------------------- Problem 8
check("p8-moments", "fully symmetric fourth moments: 5 numbers in the plane, 15 in space",
      sp.binomial(4 + 1, 1) == 5 and sp.binomial(4 + 2, 2) == 15, [r"$5$ numbers in the plane and $15$ in space"])

# ---------------------------------------------------------------- Problem 11
mu_ = symbols("mu", positive=True)
kp = mp = 2*mu_; bp = 2*mu_; sp_ = kp*mp/(kp + 2*mp)          # the compressible solid kappa' = mu' = 2 mu in the plane
Kf = f*kp*bp/(bp + (1 - f)*kp); Mf = f*mp*sp_/(sp_ + (1 - f)*mp)
check("p11-rectangle", "the translation by 1/(2 mu) carries the rectangle of kappa'=mu'=2mu to kappa* <= f mu/(1-f), mu* <= f mu/(2-f)",
      simplify(1/(1/Kf - 1/(2*mu_)) - f*mu_/(1 - f)) == 0 and simplify(1/(1/Mf + 1/(2*mu_)) - f*mu_/(2 - f)) == 0,
      [r"\frac{f\mu}{1-f}", r"\frac{f\mu}{2-f}", r"$\kappa'=\mu'=2\mu$"])
bnd = lambda ff: ff/(2 - ff)
fchen = sp.solve(sp.Eq(bnd(f), Q(8528, 10000)), f)[0]
check("p11-numbers", "f/(2-f) = 4/5 at f = 8/9; = 0.8528 at f = 0.9206 (rounded); 9/10 < 19/21 = its value at f = 19/20",
      bnd(Q(8,9)) == Q(4,5) and abs(float(fchen) - 0.9206) < 5e-5 and Q(9,10) < bnd(Q(19,20)) == Q(19,21),
      [r"$f=8/9$", r"$f\approx0.9206$", r"$19/20$", r"$\mu_*=9\mu/10$", r"$0.8528\mu$"])

# ---------------------------------------------------------------- Problem 12
J, g, gam, c1, c2 = symbols("J g gamma c1 c2", positive=True)
h = lambda j: Q(2,9)*(j + 1/j - 2)
aa = Q(1,4) + g; lamb = sqrt(J)*gam/aa
lower = h(J) + lamb*sqrt(J)*gam - lamb**2*aa/2
Bg = h(J) + J*gam**2/(2*aa)
gi = lambda ci: gam*(ci + g)/aa
energy = h(J) + (J/2)*Q(1,2)*(gi(0)**2/(0 + g) + gi(Q(1,2))**2/(Q(1,2) + g))
check("p12-algebra", "the lower bound and the energy of the layered deformation both equal B_g; the layer shears average to gamma",
      simplify(lower - Bg) == 0 and simplify(energy - Bg) == 0 and simplify((gi(0) + gi(Q(1,2)))/2 - gam) == 0)
Bnum = lambda gf, Jv, gv: h(Jv) + Jv*gv**2/(2*(Q(1,4) + gf(Jv)))
g1 = lambda j: (1 + j)/2
g2 = lambda j: sqrt(j)
check("p12-numbers", "h(1/4)=1/2; minimal energies 9/14 (g1) and 2/3 (g2) at J=1/4, gamma=1; 2 gamma^2/5 for both at J=1",
      h(Q(1,4)) == Q(1,2) and Bnum(g1, Q(1,4), 1) == Q(9,14) and Bnum(g2, Q(1,4), 1) == Q(2,3)
      and simplify(Bnum(g1, 1, gam) - 2*gam**2/5) == 0 and simplify(Bnum(g2, 1, gam) - 2*gam**2/5) == 0,
      [r"$9/14$", r"$2/3$", r"$2\gamma^2/5$"])
j = symbols("j", positive=True)
check("p12-convexity", "h is convex, g1 and g2 are concave on (0, infinity); |Q(F)|^2 = |F|^2 - 2 det F",
      simplify(sp.diff(h(j), j, 2) - Q(4,9)/j**3) == 0 and sp.diff(g1(j), j, 2) == 0 and simplify(sp.diff(g2(j), j, 2) + 1/(4*j**Q(3,2))) == 0
      and expand((sp.Symbol("a11") - sp.Symbol("a22"))**2 + (sp.Symbol("a12") + sp.Symbol("a21"))**2
                 - (sp.Symbol("a11")**2 + sp.Symbol("a22")**2 + sp.Symbol("a12")**2 + sp.Symbol("a21")**2
                    - 2*(sp.Symbol("a11")*sp.Symbol("a22") - sp.Symbol("a12")*sp.Symbol("a21")))) == 0)

# ---------------------------------------------------------------- Problem 14
kap, mu = symbols("kappa mu", positive=True)
def rect(d):
    beta = Q(2*(d - 1), d)
    s = kap*mu/(kap + 2*mu) if d == 2 else mu*(9*kap + 8*mu)/(6*(kap + 2*mu))
    kmax = f*kap*beta*mu/(beta*mu + (1 - f)*kap); mmax = f*mu*s/(s + (1 - f)*mu)
    kmin = (kap + (1 - f)*beta*mu)/f;            mmin = (mu + (1 - f)*s)/f
    return beta, s, kmax, mmax, kmin, mmin
ok14 = True
for d in (2, 3):
    beta, s, kmax, mmax, kmin, mmin = rect(d)
    # Hashin and Shtrikman bounds in their usual two-phase form, second phase void (moduli 0) or rigid (infinite)
    k2, m2 = symbols("k2 m2", positive=True)
    hs_k = kap + (1 - f)/(1/(k2 - kap) + f/(kap + beta*mu))
    zeta = (kap + 2*mu)/(2*mu*(kap + mu)) if d == 2 else 6*(kap + 2*mu)/(5*mu*(3*kap + 4*mu))
    hs_m = mu + (1 - f)/(1/(m2 - mu) + f*zeta)
    ok14 &= simplify(hs_k.subs(k2, 0) - kmax) == 0 and simplify(hs_m.subs(m2, 0) - mmax) == 0
    ok14 &= simplify(sp.limit(hs_k, k2, sp.oo) - kmin) == 0 and simplify(sp.limit(hs_m, m2, sp.oo) - mmin) == 0
check("p14-hs", "the corners of the rectangles are the bounds of Hashin and Shtrikman with a void or a rigid second phase, d = 2, 3", ok14)
beta, s, kmax, mmax, kmin, mmin = rect(3)
sub = {kap: Q(1,3), mu: Q(1,2), f: Q(1,2)}
check("p14-example", "kappa=1/3, mu=1/2, f=1/2, d=3: kappa_max = 2/15, mu_max = 7/44",
      kmax.subs(sub) == Q(2,15) and mmax.subs(sub) == Q(7,44), [r"$\kappa_{\max}=2/15$", r"$\mu_{\max}=7/44$"])

bad = [cid for cid, good in results if not good]
print("\n%d checks, %d failed%s" % (len(results), len(bad), (": " + ", ".join(bad)) if bad else ""))
sys.exit(1 if bad else 0)
