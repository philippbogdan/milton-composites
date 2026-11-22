# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy", "scipy", "python-flint>=0.7"]
# ///
"""Transfer real exterior circle measurements to the Schwarz ray under real Hessian bounds."""
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np
from flint import arb, ctx
from scipy.optimize import linprog
from scipy.special import roots_legendre

from certify_physical_obstacle import rational
from certify_rotation_upper import Values


HERE = Path(__file__).resolve().parent
WORK = 900
HEAD = 340
MESH = 4096
NPHI = 2048
CENTER = rational("0.488491617")
RHO = 1 - (778 + 285 * arb(17).sqrt()) / (4 * 832)
KAPPA = (1 - RHO) / 3


def exact(fraction):
    return arb(fraction.numerator) / fraction.denominator


def parameters():
    axial = [Fraction(k, 100) for k in (0, 12, 27, 47, 68)]
    radial = [Fraction(3, 100) + j * Fraction(57, 1100) for j in range(12)]
    radial += [Fraction(64, 100) + j * Fraction(29, 900) for j in range(10)]
    return [(p, s) for p in axial for s in radial]


def moments(pf, sf):
    """Moments of a normalized solid zonal harmonic in the two circle measurements."""
    ctx.prec = 3 * WORK + 128
    p, s = exact(pf), exact(sf)
    q2 = s**2 * (1 - p**2)
    eta2 = p**2 + q2
    z = [arb(1), p]
    diff = [arb(1), p]
    for l in range(1, WORK + 2):
        z.append(((2*l + 1)*p*z[-1] - l*eta2*z[-2])/(l+1))
    for l in range(1, WORK):
        diff.append(((2*l + 5)*p*diff[-1] - l*eta2*diff[-2])/(l+5))
    summed = [4*(p**(l+2) - z[l+2])/((l+1)*(l+2)*q2) for l in range(WORK+1)]
    ctx.prec = 145
    return np.array([[v + 0 for v in row] for row in (summed, diff)], dtype=object)


def geometric_tail(t, first):
    v = abs(t)
    return v**first * (((2*first+1)/(1-v**2)) + 2*v**2/(1-v**2)**2).sqrt()


def measurements(evaluator, rings, radius, cap, body_diagonal=False):
    angles = [arb(2*k)/NPHI for k in range(NPHI)]
    cos = np.array([float(a.cos_pi()) for a in angles])
    sin = np.array([float(a.sin_pi()) for a in angles])
    co2 = np.array([float((2*a).cos_pi()) for a in angles])
    R = radius
    center = rational("0.522104") if body_diagonal else CENTER
    norm = arb(3 if body_diagonal else 2).sqrt()
    assert center/norm + R < rational("0.5")
    ps = [exact(p) for p, _ in rings]
    qs = [exact(s)*(1-p*p).sqrt() for p, (_,s) in zip(ps, rings)]
    xx = np.array([float(center + R*p) for p in ps])[:,None]
    rr = np.array([float(R*q) for q in qs])[:,None]
    # Each Cartesian input differs by <1e-14 from its exact value. The C
    # evaluator includes this error in both comparisons on the enlarged chamber.
    def interval(x, u, z):
        # The largest cubic coordinate is at least the mean of the two or
        # three coordinates in the ray direction throughout each exterior ring.
        assert center/norm > rational("0.27")
        if body_diagonal:
            a, b = float((arb(2)/3).sqrt()), float(1/arb(3).sqrt())
            return evaluator.interval(a*x+b*z, u, b*x-a*z)
        return evaluator.interval(x,u,z)
    low, high = interval(xx, rr*cos, rr*sin)
    axis_lo, axis_hi = interval(xx[:,0], 0, 0)
    mid, width = (high + low)/2, (high - low)/2
    vals = [np.mean(mid, axis=1), np.mean(mid*co2, axis=1)]
    errors = [np.mean(width, axis=1), np.mean(width*abs(co2), axis=1)]
    # Positive normalized weights; this also bounds sequential summation,
    # cosine rounding, scaling the input arrays and forming the two midpoints.
    peak = np.max(np.abs(low) + np.abs(high), axis=1)
    guard = 4e-12*peak + 1e-23
    intervals = [[], []]
    for j,(p,q) in enumerate(zip(ps,qs)):
        eta = (p*p + q*q).sqrt()
        assert eta < rational("0.964")
        # Remove the affine part and |X-center|^2/6 from the potential. The
        # harmonic remainder is <= (cap+2)*R^2/2 on the real comparison ball.
        # Both quadratures are exact through grade NPHI-3. Use 2l+1 as a
        # convenient majorant for sqrt(2l+1) in the later homogeneous grades.
        k = NPHI - 2
        az_error = (cap+2)*R**2*eta**k*((2*k+1)/(1-eta) + 2*eta/(1-eta)**2)
        center_value = arb(axis_lo[j]).union(arb(axis_hi[j]))
        for mode in (0,1):
            err = arb(float(errors[mode][j] + guard[j])) * rational("1.0000000001")
            ring = arb(float(vals[mode][j])) + arb(0,err)
            if mode == 0:
                reading = 2*KAPPA + 4*(RHO*(ring-center_value) + arb(0,az_error))/(R*q)**2
            else:
                reading = 8*(RHO*ring + arb(0,az_error))/(R*q)**2
            intervals[mode].append(reading)
    return intervals


class ResidualIntegral:
    def __init__(self):
        cosines = np.array([float((arb(i)/MESH).cos_pi()) for i in range(2*MESH)])
        nodes = np.arange(MESH+1)
        self.sines = np.array([float((arb(int(i))/MESH).sin_pi()) for i in nodes])
        cos_matrix = cosines[np.outer(np.arange(HEAD+1), nodes) % (2*MESH)]
        # Generating function: P_l(cos theta) is a convex combination of
        # cos((l-2j)theta) with weights b_j*b_(l-j), b_j=binom(2j,j)/4^j.
        b = [arb(1)]
        for j in range(1, HEAD+1):
            b.append(b[-1]*(2*j-1)/(2*j))
        transform = np.zeros((HEAD+1,HEAD+1))
        for l in range(HEAD+1):
            for j in range(l//2+1):
                k = l-2*j
                transform[l,k] = float((2 if k else 1)*b[j]*b[l-j])
        self.basis = transform @ cos_matrix

    def samples_and_error(self, coeff, unresolved):
        major = sum(abs(c) for c in coeff[:HEAD+1])
        c = np.array([float(v) for v in coeff[:HEAD+1]])
        conversion = sum(abs(v-arb(float(f))) for v,f in zip(coeff,c))
        samples = (c @ self.basis)*self.sines
        # All products/sums above have at most MESH+1 terms. Absolute row
        # sums in the cosine transform are one, and each |cos|,|sin| <= 1.
        roundoff = conversion*2 + (1+major)*rational("2e-10")
        second = sum((l+1)**2*abs(v) for l,v in enumerate(coeff[:HEAD+1]))
        interpolate = arb.pi()**3*second/(16*MESH**2)
        later = sum(v*v/(2*l+1) for l,v in enumerate(coeff[HEAD+1:],HEAD+1)).sqrt()
        return samples, roundoff + interpolate + later + unresolved

    @staticmethod
    def trapezoid(samples):
        return arb(float(np.sum(samples)))*arb.pi()/(2*MESH)

    def upper(self, coeff, unresolved):
        samples, error = self.samples_and_error(coeff, unresolved)
        return self.trapezoid(np.abs(samples)) + error


class AxisEnclosure:
    def __init__(self, evaluator, rings, table, integral, radius, cap):
        self.radius, self.cap = radius, cap
        self.table, self.integral = table, integral
        self.obs = measurements(evaluator, rings, radius, cap)
        etas = [(exact(p)**2 + exact(s)**2*(1-exact(p)**2)).sqrt() for p,s in rings]
        self.tails = [geometric_tail(e, WORK+1) for e in etas]
        # This coarse calculation only proposes rational weights. Every
        # resulting linear combination is independently checked below.
        mu, weights = roots_legendre(420)
        self.mu, self.weights = mu, weights/2
        n = 310
        legs = np.polynomial.legendre.legvander(mu,n)
        kernel = ((2*np.arange(n+1)+1)*legs).T*self.weights
        self.proposals = [np.array(row[:,:n+1], dtype=float) @ kernel for row in table]
        self.order = np.array([2*l+1 for l in range(WORK+1)],dtype=object)

    def bound(self, depth, mode, sign):
        t = -depth / self.radius
        tx = float(t)
        kernel = (1-tx**2)*self.weights/(1+tx**2-2*tx*self.mu)**1.5
        obs = self.obs[mode]
        lo = np.array([float(v.lower()) for v in obs])
        hi = np.array([float(v.upper()) for v in obs])
        p = self.proposals[mode]
        for slack in (1e-8, 3e-8, 2e-7):
            res = linprog(-sign*kernel, A_ub=np.vstack((p,-p)), b_ub=np.r_[hi+slack,-lo+slack],
                          bounds=(-float(self.cap),float(self.cap)), method="highs",
                          options={"primal_feasibility_tolerance": 1e-8,
                                   "dual_feasibility_tolerance": 1e-8})
            if res.success:
                break
        assert res.success, res.message
        n = len(obs)
        weights = np.rint(sign*1e9*(res.ineqlin.marginals[n:]-res.ineqlin.marginals[:n]))
        cand = [(j, arb(int(w))/10**9) for j,w in enumerate(weights) if w != 0]
        measured = sum(w*obs[j] for j,w in cand)
        coeff = np.array([t**l for l in range(WORK+1)], dtype=object)
        tail = geometric_tail(abs(t), WORK+1)
        for j,w in cand:
            coeff -= w*self.table[mode,j]
            tail += abs(w)*self.tails[j]
        error = self.cap*self.integral.upper(self.order*coeff,tail)
        return (measured+error).upper() if sign>0 else (measured-error).lower()


def check_case(evaluator, rings, table, integral, radius, cap):
    R, M = rational(radius), arb(cap)
    test = AxisEnclosure(evaluator, rings, table, integral, R, M)
    depths = list(range(0,41,4)) + [42]
    previous = None
    zmin, xmin, first = arb(1), arb(1), arb(1)
    for depth in depths:
        d = arb(depth)/1000
        s_low = test.bound(d,0,-1)
        s_hi = test.bound(d,0,1)
        j_hi = test.bound(d,1,1)
        z = (s_low-j_hi)/2
        x = 1-s_hi
        u_lo = (s_low+test.bound(d,1,-1))/2 if depth <= 28 else None
        if previous is not None:
            pd,pz,px,pu = previous
            # A real harmonic function of modulus <= M in a ball of radius b
            # has |axial second derivative| <= 2 sqrt(5) M / b^2 at its center.
            b = R-d
            interp = arb(5).sqrt()*M*(d-pd)**2/(4*b**2)
            zmin = min(zmin, (min(z,pz)-interp).lower())
            xmin = min(xmin, (min(x,px)-interp).lower())
            if u_lo is not None:
                first = min(first, (min(u_lo,pu)-interp).lower())
        previous = (d,z,x,u_lo)
    u_hi = (s_hi+j_hi)/2
    print("radius", radius, "cap", cap, "H_uu endpoint <", float(u_hi.upper()),
          "H_zz segment >",float(zmin), "H_nn segment >",float(xmin),
          "H_uu through .028 >",float(first), flush=True)
    assert u_hi < 0 and zmin > 0 and xmin > 0 and first > 0


def main():
    ctx.prec = 145
    rings = parameters()
    table = np.array([moments(p,s) for p,s in rings], dtype=object).transpose(1,0,2)
    integral = ResidualIntegral()
    with TemporaryDirectory(dir=HERE) as tmp:
        evaluator = Values(tmp, sharp=True)
        for radius, cap in [("0.064",1), ("0.068",2), ("0.075",3), ("0.080",5)]:
            check_case(evaluator,rings,table,integral,radius,cap)


if __name__ == "__main__":
    main()
