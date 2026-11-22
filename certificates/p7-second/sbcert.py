# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy", "python-flint==0.9.0"]
# ///
"""Computer-assisted existence proof of a hole-free solid on the second disk branch of the test phases.

Statement checked (see PROOF.md):  for F = 1/100 there is a real-analytic Jordan curve, three-fold and mirror symmetric,
bounding a solid D of area F in each cell of the triangular lattice of unit cell area, with disjoint translates,
mean(g) = 0 and W == r*(F) (PLANAR_SOLIDS.md, Proposition 2), r*(F) = (35 sqrt113 - 100)/352 + (25 + 5 sqrt113) F/88.

All inequalities are verified in ball arithmetic (python-flint) or exact integer arithmetic.  Floating point is used only
to propose the trial objects (inverse of the tangent, inverse of the divided difference, the matrix part of the
approximate inverse, the high-frequency parametrix); every proposal is verified by an exact product.

usage:  uv run sbcert.py [reference.json]
"""
import sys, os, json, time, argparse
from fractions import Fraction
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from flint import arb, acb, arb_poly, arb_mat, ctx, fmpz
import sbrig
from sbrig import LS, SIG, TAU, CN, wpow, up, exact
import sbkernel
import sblattice

ap = argparse.ArgumentParser()
ap.add_argument('ref', nargs='?', default=os.path.join(os.path.dirname(os.path.abspath(__file__)), 'reference.json'))
ap.add_argument('--out', default=None)
ap.add_argument('--nK', type=int, default=7680)        # kernel grid
ap.add_argument('--LK', type=int, default=900)         # kernel truncation for the residual
ap.add_argument('--LKd', type=int, default=330)        # kernel truncation in the finite derivative
ap.add_argument('--L', type=int, default=270)          # multiplier truncation
ap.add_argument('--LQ2', type=int, default=360)        # truncation of 2/G in the finite derivative
ap.add_argument('--bH', type=int, default=150)
ap.add_argument('--bGam', type=int, default=210)
ap.add_argument('--pad', type=int, default=270)
ap.add_argument('--B', type=int, default=600)         # band of the trial inverse of D
ap.add_argument('--rho', default='1/64')               # rho = 1 + this
ap.add_argument('--lam', type=int, default=20)         # weight of the area residual in Y
ap.add_argument('--F', default='1/100')
ap.add_argument('--quick', action='store_true')
ap.add_argument('--cache-dir', default=None)   # development only
args = ap.parse_args()
ctx.prec = 256
T0 = time.time()
REPORT = {}


FAILED = []


def check(cond, msg):
    if not cond:
        FAILED.append(msg)
        print('CHECK FAILED: ' + msg, flush=True)
        if not args.quick:
            raise SystemExit('certificate failed: ' + msg)


def log(*a):
    print(('[%6.0fs] ' % (time.time() - T0)) + ' '.join(str(x) for x in a), flush=True)


def f(x):
    return float(x.mid()) if isinstance(x, arb) else float(x)


def rec(key, val):
    REPORT[key] = f(val) if isinstance(val, arb) else val
    return val


# ================================================================================================ data
ref = json.load(open(args.ref))
PA, PS = ref['PA'], ref['PS']
Aint = {int(k): int(v) for k, v in ref['A'].items()}
a = {k: arb((v, -PA)) for k, v in Aint.items()}
gam = LS.from_dict(a)
G = gam.N()
RG = G.R()
psi = LS.from_dict({int(k): arb((int(v), -PS)) for k, v in ref['S'].items()})
nu = G * psi
Fn, Fd = map(int, args.F.split('/'))
Fa = arb(Fn) / Fd
s113 = arb(113).sqrt()
r = (35 * s113 - 100) / 352 + (25 + 5 * s113) * Fa / 88
lam = arb(args.lam)
rho = arb(1) + exact(Fraction(args.rho))
Kg = max(abs(k) for k in a)
log('curve: %d coefficients, degree %d ; r*(F) = %s' % (len(a), Kg, r.str(25)))
rec('r_star', r)
assert all(k % 3 == 1 for k in a) and all(int(k) % 3 == 0 for k in ref['S'])
nG_s, nG_r = G.norm('s'), G.pnorm(rho)
ngam_s, ngam_r = gam.norm('s'), gam.pnorm(rho)
nNG_s = G.N().norm('s')
log('||gamma||_sig %.5f  ||G||_sig %.5f  ||NG||_sig %.4f  ||gamma||_rho %.5f ||G||_rho %.5f' % (f(ngam_s), f(nG_s), f(nNG_s), f(ngam_r), f(nG_r)))

# ================================================================================================ 1. divided difference
log('1. inverse of the divided difference D(w,v) = (gamma(v)-gamma(w))/(v-w) in the Wiener algebra, weight rho = %s' % rho.str(8))
deltaD, nUr, nUs, _ = sbkernel.trial_inverse(Aint, PA, args.B, rho, log=lambda *x: log(*x))
check(deltaD < 1, 'trial inverse of D')
d_rho = up(nUr / (1 - deltaD))
d_sig = up(nUs / (1 - deltaD))
rec('D_trial_defect', deltaD); rec('Dinv_rho', d_rho); rec('Dinv_sig', d_sig)
log('   ||D^-1||_rho <= %.3f   ||D^-1||_sig <= %.3f' % (f(d_rho), f(d_sig)))

# ================================================================================================ 2. kernel
log('2. kernel enclosure')
Dint = sbkernel.divided_difference_int(Aint)
vdD = arb(0)
for (i, j), c in Dint.items():
    vdD += abs(j) * abs(c) * wpow(rho, abs(i) + abs(j))
vdD = up(vdD / arb(2) ** PA)
Alat, G6, gbound = sblattice.hex_constants(40)
u_r = up(2 * ngam_r)
assert u_r < Alat


def lattice_sum(u):
    """upper bound of sum_k |G_{6k}| u^{6k-1}, u < A"""
    s = arb(0)
    for k in range(1, 40):
        s += G6[k].abs_upper() * u ** (6 * k - 1)
    tail = arb(0)
    for k in range(40, 400):
        tail += gbound(k) * u ** (6 * k - 1)
    q = (u / Alat) ** 6
    tail += gbound(400) * u ** (6 * 400 - 1) / (1 - q) * 2
    return up(s + tail)


lat_r = lattice_sum(u_r)
BK = up(vdD * d_rho + nG_r * lat_r)
alias = up(2 * BK * (TAU / rho) ** (args.nK // 2))
log('   ||v dD/dv||_rho <= %.3f ; lattice part <= %.3e ; ||K||_rho <= %.2f ; alias <= %.3e' % (f(vdD), f(nG_r * lat_r), f(BK), f(alias)))
rec('K_rho_norm', BK); rec('alias', alias)
import hashlib
_key = hashlib.sha256((open(args.ref).read() + repr((args.nK, args.LK, args.rho, args.B))).encode()).hexdigest()[:16]
_cache = args.cache_dir and os.path.join(args.cache_dir, 'kernel_%s.json' % _key)
if _cache and os.path.exists(_cache):
    # development only: a cached enclosure (ball strings are outward-rounded by Arb)
    _c = json.load(open(_cache))
    blocks = {}
    for c in (0, 1):
        I, J, ent = _c[str(c)]
        Mt = arb_mat(len(I), len(J))
        for t, row in enumerate(ent):
            for s_, x in enumerate(row):
                Mt[t, s_] = arb(x)
        blocks[c] = (I, J, Mt)
    epsK = arb(_c['eps'])
    log('   kernel loaded from cache %s (development run)' % _cache)
    REPORT['kernel_from_cache'] = True
else:
    blocks, epsK = sbkernel.kernel_enclosure(a, args.nK, args.LK, alias, log=lambda *x: log(*x), KZ=16, prec=160)
    if _cache:
        _c = {'eps': epsK.str(30, radius=True)}
        for c, (I, J, Mt) in blocks.items():
            _c[str(c)] = [I, J, [[Mt[t, s_].str(60, radius=True) for s_ in range(len(J))] for t in range(len(I))]]
        json.dump(_c, open(_cache, 'w'))
ctx.prec = 256
rec('epsK', epsK)
log('   kernel error epsK <= %.3e' % f(epsK))


def block_opnorm(blk, base):
    I, J, Mt = blk
    best = arb(0)
    for tj, j in enumerate(J):
        s = arb(0)
        for ti, i in enumerate(I):
            s += Mt[ti, tj].abs_upper() * wpow(base, i)
        best = max(best, up(s / wpow(base, j)))
    return best


def opnorm(blks, base):
    """max over source frequencies j of base^-|j| sum_i |K_ij| base^|i| : the operator norm on l^1_base"""
    return max(block_opnorm(b, base) for b in blks.values())


opK_s = opnorm(blocks, SIG)
opK_t = opnorm(blocks, TAU)
log('   ||Khat||_op  sig %.4f  tau %.4f' % (f(opK_s), f(opK_t)))


def Kapply(q, blks, eps, op_s, op_t, c):
    """Kcal q for q supported on k = c mod 3.  Ball part through the block, errors as in PROOF.md (kernel section)."""
    I, J, Mt = blks[c]
    assert all(k % 3 == c for k, _ in q.items())
    vec = arb_mat(len(J), 1, [q.coef(-j) for j in J])
    out = Mt * vec
    res = LS.from_dict({i: out[t, 0] for t, i in enumerate(I)})
    if eps.is_zero() and q.et.is_zero() and q.es.is_zero():
        return res
    qb = q.pnorm(SIG)
    res.et = up(eps * qb + (op_t + eps) * q.et)
    res.es = up((op_s + eps) * q.es)
    return res


def Pfull(q, c):
    return q.pplus() + Kapply(q, blocks, epsK, opK_s, opK_t, c)


# ================================================================================================ 3. 1/G
log('3. inverse of the tangent G = w gamma\'(w)')
nQ = 4096 * 3
gv = [acb(0)] * nQ
for k, v in a.items():
    gv[k % nQ] += k * v
gvals = [x * nQ for x in acb.dft(gv, inverse=True)]
qc = acb.dft([1 / x for x in gvals])
Qd = {}
for kk in range(nQ):
    k = kk if kk < nQ // 2 else kk - nQ
    c = qc[kk].real / nQ
    if k % 3 != 2:
        continue
    m = (c.mid() * arb(2) ** 130 + arb(1) / 2).floor()
    z = int(m.unique_fmpz())
    if abs(z) > 2 ** 15:
        Qd[k] = arb((z, -130))
Qh = LS.from_dict(Qd)
EQ = LS.const(1) - G * Qh
epsQ = EQ.norm('t')
check(epsQ < 1, 'inverse of G')
Q = LS(Qh.lo, Qh.p, et=up(Qh.norm('t') * epsQ / (1 - epsQ)))
rec('Q_defect', epsQ)
log('   1/G: %d coefficients, degree %d, ||1 - G Qhat||_tau <= %.3e, ||Qhat||_tau %.2f' % (len(Qd), max(abs(k) for k in Qd), f(epsQ), f(Qh.norm('t'))))

# ================================================================================================ 4. fields and residual
log('4. fields g = P M, W = P(M conj g) and the residual')
TINY = arb((1, -200))
M = (RG * Q).scale(-1).trunc(10 ** 6, TINY)
g = Pfull(M, 1)
g = g.trunc(10 ** 6, TINY)
Rg = g.R()
MRg = (M * Rg).trunc(10 ** 6, TINY)
W = Pfull(MRg, 0)
Wre = W.re() - LS.const(r)
res_W = Wre.norm('s')
area = arb.pi() * sum((k * v * v for k, v in a.items()), arb(0))
res_A = up(abs(area - Fa))
Y0 = up(lam * res_A + res_W)
rec('residual_W', res_W); rec('residual_area', res_A); rec('Y0', Y0)
log('   |area - F| <= %.3e ; ||Re W - r||_sig <= %.3e ; Y0 = %.3e' % (f(res_A), f(res_W), f(Y0)))
log('   (polynomial part of the W residual %.3e, error terms %.3e)' % (f(Wre.pnorm(SIG)), f(Wre.err())))
log('   ||g||_sig %.4f ; ||M||_sig %.4f' % (f(g.norm('s')), f(M.norm('s'))))

# ================================================================================================ 5. finite derivative D0
log('5. multipliers of the finite derivative')
BITS = 64
Q2 = Q.scale(2)
Q2h = Q2.trunc(args.LQ2).midpoint(BITS)
Lg = RG * Rg
Lgh = Lg.trunc(args.L).midpoint(BITS)
L1h = RG.trunc(args.L).midpoint(BITS)
Mh = M.trunc(args.L).midpoint(BITS)
NW = W.N()
NWh = NW.trunc(args.L).midpoint(BITS)
GRG = G * RG
G2h = GRG.trunc(args.L).midpoint(BITS)
# truncated, rounded kernel for D0
blocks_d = {}
dropd = arb(0)
for c, (I, J, Mt) in blocks.items():
    I2 = [i for i in I if abs(i) <= args.LKd]
    J2 = [j for j in J if abs(j) <= args.LKd]
    ip = {i: t for t, i in enumerate(I)}
    jp = {j: t for t, j in enumerate(J)}
    M2 = arb_mat(len(I2), len(J2))
    for t2, j in enumerate(J2):
        for s2, i in enumerate(I2):
            x = Mt[ip[i], jp[j]]
            z = int((x.mid() * arb(2) ** BITS + arb(1) / 2).floor().unique_fmpz())
            xm = arb((z, -BITS))
            M2[s2, t2] = xm
            dropd += ((x - xm).abs_upper()) * wpow(TAU, i)
    for t, j in enumerate(J):
        for s_, i in enumerate(I):
            if abs(i) > args.LKd or abs(j) > args.LKd:
                dropd += Mt[s_, t].abs_upper() * wpow(TAU, i)
    blocks_d[c] = (I2, J2, M2)
epsKd = up(epsK + dropd)
opKd_s = opnorm(blocks_d, SIG)
opKd_t = opnorm(blocks_d, TAU)
log('   finite kernel: band %d, extra error %.3e -> epsK\' = %.3e ; ||Khat\'||_op %.4f' % (args.LKd, f(dropd), f(epsKd), f(opKd_s)))
rec('epsK_d', epsKd)


def Pd(q, c):
    return q.pplus() + Kapply(q, blocks_d, arb(0), opKd_s, opKd_t, c)


def D0(h):
    """the finite derivative on an exact class-0 symmetric series h: (area, Re-part series)"""
    ht = psi * h
    ar = 2 * arb.pi() * (ht * G2h).coef(0)
    S1 = Q2h * (L1h * ht).N()
    Sg = Q2h * (Lgh * ht).N()
    first = Pd(S1, 1)
    inner = Pd(Sg, 0) + Pd(Mh * first.R(), 0) + ht * NWh
    return ar, inner.re()


# ---------------------------------------------------------------------------------------------- derivative error
def mx(a_, b_):
    return a_ if a_ > b_ else b_


def opQN(q, m):
    return up(mx((q * m).norm('s'), (q * m.N()).norm('s')))


def opMN(m):
    return up(mx(m.norm('s'), m.N().norm('s')))


Lgpsi = Lg * psi
RGpsi = RG * psi
s_g = opQN(Q2, Lgpsi)
s_1 = opQN(Q2, RGpsi)
eQ2 = (Q2 - Q2h).norm('s')
dLg = (Lg - Lgh) * psi
dL1 = (RG - L1h) * psi
dS_g = up(eQ2 * opMN(Lgpsi) + opQN(Q2h, dLg))
dS_1 = up(eQ2 * opMN(RGpsi) + opQN(Q2h, dL1))
p_full = up(1 + opK_s + epsK)
p_hat = up(1 + opKd_s)
nM = M.norm('s')
nMh = Mh.norm('s')
eM = (M - Mh).norm('s')
eNW = ((NW - NWh) * psi).norm('s')
eG2 = ((GRG - G2h) * psi).norm('s')
termA = up(epsKd * s_g + p_hat * dS_g)
termB = up(epsKd * nM * p_full * s_1 + p_hat * eM * p_full * s_1 + p_hat * nMh * (epsKd * s_1 + p_hat * dS_1))
termC = eNW
termArea = up(2 * arb.pi() * eG2)
derr = up(lam * termArea + termA + termB + termC)
log('   ||S_g|| %.2f ||S_1|| %.2f ; eQ2 %.2e dS_g %.2e dS_1 %.2e eM %.2e eNW %.2e eG2 %.2e' % tuple(map(f, (s_g, s_1, eQ2, dS_g, dS_1, eM, eNW, eG2))))
log('   ||DH(0) - D0||_{X->Y} <= %.3e' % f(derr))
rec('derivative_error', derr)

# ================================================================================================ 6. low modes
log('6. matrix part of the approximate inverse')
Lb = max(Lgh.hi(), -Lgh.lo, L1h.hi(), -L1h.lo, Mh.hi(), -Mh.lo, NWh.hi(), -NWh.lo, G2h.hi(), -G2h.lo)
bQ2 = max(Q2h.hi(), -Q2h.lo)
bpsi = max(psi.hi(), -psi.lo)
assert Lb <= args.L and bQ2 <= args.LQ2


def cosbasis(m):
    return LS.const(1) if m == 0 else LS.from_dict({m: arb(1) / 2, -m: arb(1) / 2})


# the parametrix: Gamma ~ 2/(psi Lghat), Hhat = G/2 truncated
Hh = G.scale(arb(1) / 2).trunc(args.bH).midpoint(BITS)
bH = max(Hh.hi(), -Hh.lo)
Lp = Lgh * psi
NG = 4096 * 3
vals = np.zeros(NG, complex)
lpd = Lp.to_float()
ss = 2 * np.pi * np.arange(NG) / NG
arr = np.zeros(NG, complex)
for k, v in lpd.items():
    arr[k % NG] += v
lpv = np.fft.ifft(arr) * NG
gam_c = np.fft.fft(2 / lpv) / NG
Gd = {}
for k in range(-args.bGam, args.bGam + 1):
    if k % 3 != 2:
        continue
    z = int(round(gam_c[k % NG].real * 2.0 ** 40))
    if z:
        Gd[k] = arb((z, -40))
Gam = LS.from_dict(Gd)
bGam = max(Gam.hi(), -Gam.lo)
Xb = bH + bGam + bpsi + Lb + bQ2
HIGH = Xb + Lb + args.LKd
HIGH = 3 * (HIGH // 3)
Min = HIGH + args.pad
log('   bandwidths: L %d, 2/G %d, psi %d, H %d, Gamma %d ; X = %d ; HIGH = %d ; inputs through %d' % (Lb, bQ2, bpsi, bH, bGam, Xb, HIGH, Min))
REPORT.update(dict(HIGH=HIGH, Min=Min, X=Xb))
in_modes = list(range(0, Min + 1, 3))
cols = []
t0 = time.time()
kout = 0
for m in in_modes:
    ar, re = D0(cosbasis(m))
    assert re.err().is_zero()
    d = {k: c for k, c in re.items()}
    kout = max(kout, max((abs(k) for k in d), default=0))
    cols.append((ar, d))
out_modes = list(range(0, kout + 1, 3))
nrow = 1 + len(out_modes)
log('   %d columns, outputs through %d (%.0fs)' % (len(cols), kout, time.time() - t0))
Dmat = arb_mat(nrow, len(in_modes))
for tcol, (ar, d) in enumerate(cols):
    Dmat[0, tcol] = ar
    for tr, k in enumerate(out_modes):
        v = d.get(k, arb(0))
        Dmat[1 + tr, tcol] = v if k == 0 else 2 * v
nsq = len(in_modes)
low_out = 1 + len([k for k in out_modes if k <= HIGH])
Df = np.array([[f(Dmat[i_, j_]) for j_ in range(nsq)] for i_ in range(nsq)])
Bf = np.linalg.solve(Df, np.eye(nsq)[:, :low_out])
IB = 52
Bm = arb_mat(nsq, low_out)
for i_ in range(nsq):
    for j_ in range(low_out):
        z = int(round(Bf[i_, j_] * 2.0 ** IB))
        Bm[i_, j_] = arb((z, -IB))
Prod = Dmat * Bm
wY = [lam] + [wpow(SIG, k) for k in out_modes]
wX = [(1 + m) * wpow(SIG, m) for m in in_modes]
low_def = arb(0)
low_inv = arb(0)
for j_ in range(low_out):
    s = arb(0)
    for i_ in range(nrow):
        v = Prod[i_, j_] - (1 if i_ == j_ else 0)
        s += v.abs_upper() * wY[i_]
    low_def = max(low_def, up(s / wY[j_]))
    s = arb(0)
    for i_ in range(nsq):
        s += Bm[i_, j_].abs_upper() * wX[i_]
    low_inv = max(low_inv, up(s / wY[j_]))
log('   low columns: ||A|| <= %.3f, defect <= %.3e' % (f(low_inv), f(low_def)))
rec('low_inverse_norm', low_inv); rec('low_defect', low_def)

# ================================================================================================ 7. high modes
log('7. high-frequency parametrix A(cos ms) = Re[Gamma N^-1(H w^m)], m > %d' % HIGH)
mmin = HIGH + 3
check(mmin > Xb + Lb + args.LKd, 'bandwidth condition')
e1 = (Lp * Gam).scale(arb(1) / 2) - LS.const(1)
e2 = Q2h * Hh - LS.const(1)
ne1, nNe1, ne2 = e1.norm('s'), e1.N().norm('s'), e2.norm('s')
nQ2h, nHh, nGam, nNGam = Q2h.norm('s'), Hh.norm('s'), Gam.norm('s'), Gam.N().norm('s')
nPsiNW = (psi * NWh).norm('s')
den = arb(mmin - bH)
high_def = up(ne2 + nQ2h * nHh * (ne1 + nNe1 / den) + nPsiNW * nGam * nHh / den)
high_inv = up(nHh * (nGam + (nGam + nNGam) / den))
log('   ||e1|| %.2e ||N e1|| %.2e ||e2|| %.2e ||Q2h|| %.1f ||H|| %.3f ||Gamma|| %.2f -> defect <= %.3e, ||A|| <= %.3f' % tuple(map(f, (ne1, nNe1, ne2, nQ2h, nHh, nGam, high_def, high_inv))))
rec('high_inverse_norm', high_inv); rec('high_defect', high_def)
Anorm = mx(low_inv, high_inv)
Z0 = up(mx(low_def, high_def) + Anorm * derr)
log('   ||A|| <= %.3f ; Z0 = ||I - DH(0) A|| <= %.4f' % (f(Anorm), f(Z0)))
rec('A_norm', Anorm); rec('Z0', Z0)
check(Z0 < 1, 'Z0 < 1')

# ================================================================================================ 8. second derivative
log('8. second derivative by Cauchy estimates on a complex ball of shapes')
cnu = up(mx(nu.norm('s'), nu.N().norm('s')))
qfrac = arb(1) / 2
Rball = up(qfrac / (d_sig * SIG * cnu))
Gh = up(nG_s + cnu * Rball)
gh = up(ngam_s + nu.norm('s') * Rball)
uh = up(2 * gh)
assert uh < Alat
lat_h = lattice_sum(uh)
Dh = up(d_sig / (1 - qfrac))
tau_h = up(SIG * Gh * (Dh + lat_h))
Phi = up(lam * (arb.pi() * gh * Gh + Fa) + tau_h ** 2 + abs(r))
r_newton_max = Rball / 10
rhoC = (Rball - r_newton_max) / 2
Z2 = up(Phi / rhoC ** 2)
log('   c_nu %.3f ; complex ball radius %.3e ; tau_h %.1f ; sup||H|| <= %.3e ; Z2 <= %.3e (valid for ||h|| <= %.2e)' % tuple(map(f, (cnu, Rball, tau_h, Phi, Z2, r_newton_max))))
rec('Z2', Z2); rec('ball', Rball)

# ================================================================================================ 9. contraction
log('9. Newton-Kantorovich in the residual space')
Z2p = up(Z2 * Anorm ** 2)
rr = up(2 * Y0 / (1 - Z0))
cond = Y0 + Z0 * rr + Z2p * rr ** 2 - rr
check(cond < 0 and Anorm * rr <= r_newton_max, 'contraction')
hdist = up(Anorm * rr)
# neighbourhood of targets: Y0 -> Y0 + |r' - r*| (constant mode) still gives a contraction on the ball of radius rr2
rr2 = up((1 - Z0) / (2 * Z2p))
rr2 = rr2 if Anorm * rr2 <= r_newton_max else up(r_newton_max / Anorm)
slack = up((1 - Z0) * rr2 - Z2p * rr2 ** 2 - Y0)
log('   ball radius in Y %.3e ; ||h*||_X <= %.3e ; every |r - r*| <= %.3e is covered' % (f(rr), f(hdist), f(slack)))
rec('radius_Y', rr); rec('h_X', hdist); rec('target_slack', slack)

# ================================================================================================ 10. geometry
log('10. geometry: Jordan curve, star-shaped, inside the disk of radius 0.21')
# perturbation of the curve and of G in the sup norm: |h nu| <= ||h||_sig ||nu||_sig ; |N(h nu)| <= ||h||_X c_nu
dgam = up(hdist * nu.norm('s'))
dG = up(hdist * cnu)
rmax = up(ngam_s + dgam)
check(2 * rmax < Alat, 'disjoint translates')
# Re(G/gamma) > 0 on the circle for the reference, with Lipschitz control between n points
ngeo = 3 * 2 ** 17
vg = [acb(0)] * ngeo
vG = [acb(0)] * ngeo
for k, v in a.items():
    vg[k % ngeo] += v
    vG[k % ngeo] += k * v
gvv = [x * ngeo for x in acb.dft(vg, inverse=True)]
Gvv = [x * ngeo for x in acb.dft(vG, inverse=True)]
mingam = min(((x.real ** 2 + x.imag ** 2).sqrt()).lower() for x in gvv)
step = 2 * arb.pi() / ngeo
gmin = (mingam - step * nG_s).lower()
check(gmin > 0, 'min |gamma| > 0')
lip = up((nNG_s * ngam_s + nG_s ** 2) / gmin ** 2)
ratios = [(Gv / gv_).real for Gv, gv_ in zip(Gvv, gvv)]
minre = min(x.lower() for x in ratios)
star_ref = (minre - step * lip).lower()
# winding number of the reference: (1/2 pi) int Re(G/gamma) ds, from the node average with the Lipschitz bound
avg = sum(ratios, arb(0)) / ngeo
wind_lo, wind_hi = (avg - step * lip).lower(), (avg + step * lip).upper()
check(wind_lo > arb(1) / 2 and wind_hi < arb(3) / 2, 'winding number one')
gmin2 = gmin - dgam
pert = up((dG * (ngam_s + dgam) + nG_s * dgam) / (gmin2 * gmin))
log('   min|gamma| >= %.5f ; min Re(G/gamma) on nodes %.5f ; Lipschitz %.1f ; lower bound %.5f ; perturbation <= %.2e' % tuple(map(f, (gmin, minre, lip, star_ref, pert))))
check(star_ref - pert > 0, 'star-shaped')
log('   max|gamma*| <= %.5f < A/2 = %.5f : translates are disjoint' % (f(rmax), f(Alat / 2)))
rec('star_margin', star_ref - pert); rec('max_radius', rmax)
import flint as _fl
REPORT['python_flint'] = _fl.__version__
# Verify the published decimal constants against balls before formatting any output.
publication = [(BK, "204.341", "kernel"), (Y0, "3.391e-18", "residual"),
               (Anorm, "48.50", "inverse"), (Z0, ".0082", "defect"),
               (Z2, "1.04e10", "curvature"), (derr, "1.683e-4", "derivative_error"),
               (rmax, ".2075", "outer_radius")]
for value, ceiling, name in publication:
    check(value < arb(ceiling), "published upper bound for " + name)
alternate = arb(6) / 10**18
slack_alternate = alternate - (Y0 + Z0 * alternate + Z2p * alternate**2)
lipschitz_alternate = Z0 + 2 * Z2p * alternate
check(slack_alternate > arb("2.55e-18"), "published invariant-ball slack")
check(lipschitz_alternate < arb(".0085"), "published Lipschitz bound")
check(Anorm * alternate < arb("2.91e-16") and Anorm * alternate <= r_newton_max, "published displacement bound")
REPORT["publication_bounds"] = {name: ceiling for _, ceiling, name in publication}
REPORT["publication_bounds"].update(radius_Y="6e-18", slack_lower="2.55e-18", lipschitz_upper=".0085", displacement_upper="2.91e-16")
log('diagnostic values below are rounded for display; publication bounds above use interval comparisons:')
for line in [
        '  ||1 - D0 U||_rho = %.3e < 1  (rho = 1 + %s), ||D0^-1||_rho <= %.3f, ||D0^-1||_sig <= %.3f' % (f(deltaD), args.rho, f(d_rho), f(d_sig)),
        '  ||K||_rho <= %.3f ; kernel error eps_K <= %.3e (alias %.3e, grid %d, band %d)' % (f(BK), f(epsK), f(alias), args.nK, args.LK),
        '  ||1 - G Qhat||_tau <= %.3e' % f(epsQ),
        '  Y0 = lambda|area - F| + ||Re W - r*||_sig <= %.3e  (lambda = %d)' % (f(Y0), args.lam),
        '  ||DH(0) - D0||_{X->Y} <= %.3e' % f(derr),
        '  matrix part: defect <= %.3e, norm <= %.3f ; parametrix (m >= %d): defect <= %.3e, norm <= %.3f' % (f(low_def), f(low_inv), HIGH + 3, f(high_def), f(high_inv)),
        '  ||A|| <= %.3f ; Z0 <= %.4f' % (f(Anorm), f(Z0)),
        '  Z2 <= %.3e on ||h||_X <= %.3e' % (f(Z2), f(r_newton_max)),
        '  Y0 + Z0 r + Z2 ||A||^2 r^2 - r = %s < 0 at r = %.3e ; ||h*||_X <= %.3e ; targets |r - r*| <= %.3e' % (cond.str(5), f(rr), f(hdist), f(slack)),
        '  min Re(G*/gamma*) >= %.4f > 0, winding number 1 ; max|gamma*| <= %.5f < A/2 = %.5f' % (f(star_ref - pert), f(rmax), f(Alat / 2))]:
    log(line)
if FAILED:
    log('NOT PROVED: failed checks: ' + '; '.join(FAILED))
    REPORT['proved'] = False
else:
    log('PROVED: exact solid exists (see PROOF.md for the statement).  total time %.0fs' % (time.time() - T0))
    REPORT['proved'] = True
REPORT['time_s'] = time.time() - T0
if args.out:
    json.dump(REPORT, open(args.out, 'w'), indent=1)

if FAILED:
    raise SystemExit(1)
