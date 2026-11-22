# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy", "python-flint>=0.7"]
# ///
"""Check polynomial barriers for the actual simple cubic continuum obstacle."""
from fractions import Fraction
from pathlib import Path
import math
import numpy as np
from flint import arb, ctx

HERE = Path(__file__).resolve().parent
DATA = HERE / "physical_obstacle.npz"
SCALE = 1 << 60
UNIT = 2.0**-52
TINY = 1e-290
QUANT = 1.0 + 1e-13


def outward(x):
    return QUANT*x + TINY


class Ball:
    """Pointwise midpoints with one certified absolute error for the whole array."""
    __array_priority__ = 1000

    def __init__(self, value, error=0.0):
        self.v = np.asarray(value, dtype=np.float64)
        self.e = error
        self.m = float(np.max(np.abs(self.v)))

    @staticmethod
    def box(value):
        return value if isinstance(value, Ball) else Ball(value)

    def __add__(self, other):
        other = self.box(other)
        return Ball(self.v + other.v, outward(self.e+other.e+UNIT*(self.m+other.m)))

    __radd__ = __add__

    def __neg__(self):
        return Ball(-self.v, self.e)

    def __sub__(self, other):
        return self + (-self.box(other))

    def __rsub__(self, other):
        return self.box(other) - self

    def __mul__(self, other):
        other = self.box(other)
        error = self.m*other.e + other.m*self.e + self.e*other.e + UNIT*self.m*other.m
        return Ball(self.v * other.v, outward(error))

    __rmul__ = __mul__


def rational(q):
    q = Fraction(q)
    return arb(q.numerator) / q.denominator


class Grid:
    """Arb enclosures for T_k(2s-1) at Chebyshev extrema on an arbitrary interval."""
    def __init__(self, lower, upper, intervals, degree, squared=False):
        low, high = rational(lower), rational(upper)
        table = np.empty((intervals+1, degree+1))
        param = np.empty(intervals+1)
        var = np.empty(intervals+1)
        for j in range(intervals+1):
            a = low if not intervals else low+(high-low)*(1+(arb(j)/intervals).cos_pi())/2
            s = a*a if squared else a
            param[j], var[j] = float(a), float(s)
            for number, val in ((a,param[j]),(s,var[j])):
                assert abs(number-arb(val)) < arb(2)**-48
            before, cur = arb(1), 2*s-1
            for k in range(degree+1):
                term = before if k==0 else cur
                val = float(term)
                assert abs(term-arb(val)) < arb(2)**-49 * max(1.,abs(val))
                table[j,k] = val
                if k:
                    before,cur = cur,2*(2*s-1)*cur-before
        self.param = param
        self.var = var
        self.table = table
        self.mag = max(1., float(np.max(np.abs(table))))


def exact_derivative(coeff, axis, times):
    """Differentiate the shifted Chebyshev coefficients in integer arithmetic."""
    old = np.moveaxis(coeff,axis,0)
    for _ in range(times):
        degree = len(old)-1
        new = np.zeros_like(old[:-1])
        for i in range(degree,0,-1):
            new[i-1] = 4*i*old[i]
            if i+1 < degree:
                new[i-1] += new[i+1]
        new[0] //= 2
        old = new
    return np.moveaxis(old,0,axis)


def contract(coeff, table, axis):
    # All sums are explicit sequential binary64 sums in this one dimension.
    # Leading rows may be batched. No transform-library error estimate is used.
    values = np.moveaxis(coeff,axis,-1)
    out = np.zeros(values.shape[:-1]+(len(table),))
    for k in range(values.shape[-1]):
        out += values[...,k,None] * table[:,k]
    return np.moveaxis(out,-1,axis)


class Sampled:
    def __init__(self, coeff, orders, grids):
        c = coeff
        for i,n in enumerate(orders):
            if n:
                c = exact_derivative(c,i,n)
        total = int(np.abs(c).sum())
        norm = outward(float(total)/SCALE)
        self.error = outward(norm * math.prod(g.mag for g in grids)
                             * (2.0**-49*len(grids)+UNIT*(4*sum(c.shape)+12)))
        value = c.astype(np.float64)/SCALE
        for i in range(len(grids)-1,0,-1):
            value = contract(value, grids[i].table, i)
        self.coef = value
        self.table = grids[0].table

    def rows(self, start, end):
        return Ball(contract(self.coef, self.table[start:end],0), self.error)


def surface_functions(g, grids):
    return [Sampled(g,orders,grids).rows(0,len(grids[0].var)) for orders in
            ((0,0),(1,0),(0,1),(2,0),(1,1),(0,2))]


def numerator(mode, t, v, w, m, shape, func, target=None):
    g,gv,gw,gvv,gvw,gww = shape
    p,pt,pv,pw,ptt,ptv,ptw,pvv,pvw,pww = func
    h = 0.5-g
    x = g+h*t
    if mode=="positive":
        return p
    S = v*gv+w*gw
    root = 2*p+t*pt
    ft = t*root
    ftv,ftw = t*(2*pv+t*ptv), t*(2*pw+t*ptw)
    ftt = 2*p+4*t*pt+t*t*ptt
    if mode=="seam" or mode=="seam_slope":
        A = x+2*(1-t)*((v+m)*gv+w*gw)
        B = (v+m)*pv+w*pw
        if mode=="seam":
            return A*root-2*h*t*B
        gm = 2*m*gv
        Am = (1-t)*(gm+2*((2*m+1)*gv + 2*m*((v+m)*gvv+w*gvw)))
        Bm = (2*m+1)*pv+2*m*((v+m)*pvv+w*pvw)
        return Am*root + A*2*m*(2*pv+t*ptv) + 2*t*(gm*B-h*Bm)
    fV,fW = t*t*pv,t*t*pw
    if mode=="face" or mode=="face_slope":
        C = x+2*(1-t)*S
        NX = C*ft - 2*h*(v*fV+w*fW)
        if mode=="face":
            # nearest binary64 with a separate enclosure of the optical scalar
            return NX - HALF_SLOPE*h*x
        NXt = (h-2*S)*ft+C*ftt-2*h*(v*ftv+w*ftw)
        slope = 0.25 if target is None else target
        return x*NXt-h*NX-slope*h*h*x*x
    vv,vw,ww = 4*v*(v+1),4*v*w,4*w*(w+1)
    vG,wG = vv*gv+vw*gw,vw*gv+ww*gw
    GG = gv*vG+gw*wG
    lG = vv*gvv+2*vw*gvw+ww*gww+(6*v+2)*gv+(6*w+2)*gw
    bV,bW = -2*v*x-(1-t)*vG,-2*w*x-(1-t)*wG
    ctt = x*x + 4*(1-t)*x*S + (1-t)*(1-t)*GG
    lt = 2*(gv*bV+gw*bW) - (1-t)*h*lG
    residual = (ctt*ftt + 2*h*(bV*ftv+bW*ftw)+lt*ft
            +h*h*(t*t*(vv*pvv+2*vw*pvw+ww*pww)+(6*v+2)*fV+(6*w+2)*fW-x*x))
    if mode=="lap_margins":
        margin=target*h*h*x*x
        return margin+residual,margin-residual
    return residual if target is None else residual + target*h*h*x*x


def prove_range(g, P, mode, degrees, limits, resolution=5, target=None):
    G, Pdeg = g.shape[0]-1, np.array(P.shape)-1
    ns = [resolution*d if lo!=hi else 0 for d,(lo,hi) in zip(degrees,limits)]
    grids = [Grid(lo,hi,n,max(int(Pdeg[i]),G) if i else int(Pdeg[0]),
                  squared=(i==1 and mode in ("seam","seam_slope")))
             for i,((lo,hi),n) in enumerate(zip(limits,ns))]
    geo = surface_functions(g,grids[1:])
    orders = [(0,0,0),(1,0,0),(0,1,0),(0,0,1),(2,0,0),(1,1,0),
              (1,0,1),(0,2,0),(0,1,1),(0,0,2)]
    Ps = [Sampled(P,o,grids) for o in orders]
    v=Ball(grids[1].var[None,:,None],2.0**-48)
    w=Ball(grids[2].var[None,None,:],2.0**-48)
    m=Ball(grids[1].param[None,:,None],2.0**-48)
    lo,hi = math.inf,-math.inf
    for start in range(0,len(grids[0].var),2):
        end = min(start+2,len(grids[0].var))
        t = Ball(grids[0].var[start:end,None,None],2.0**-48)
        r = numerator(mode,t,v,w,m,geo,[p.rows(start,end) for p in Ps],target)
        for value in r if isinstance(r,tuple) else (r,):
            lo=min(lo, np.nextafter(float(np.min(value.v))-value.e,-np.inf))
            hi=max(hi, np.nextafter(float(np.max(value.v))+value.e,np.inf))
    # For a real trigonometric polynomial of degree d, Bernstein's derivative
    # bound gives ||p''|| <= d^2 ||p||. At a maximum of |p| the derivative
    # vanishes, including the folded endpoints for polynomials in cos(theta).
    factor=arb(1)
    for d,n in zip(degrees,ns):
        if n:
            factor /= 1-(arb.pi()*d/(2*n))**2/2
    mid,rad = (arb(lo)+arb(hi))/2,(arb(hi)-arb(lo))/2
    lower,upper = mid-factor*rad,mid+factor*rad
    print(mode, "continuum bounds",float(lower),float(upper),flush=True)
    return lower,upper


def check():
    global HALF_SLOPE
    ctx.prec=140
    b = 832/(778+285*arb(17).sqrt())
    slope = (1-b)/6
    mid=float(slope)
    assert abs(slope-arb(mid)) < arb(2)**-55
    HALF_SLOPE=Ball(mid,2.0**-55)
    data=np.load(DATA,allow_pickle=False)
    g,P = data["g"].astype(object),data["P"].astype(object)
    assert g.shape[0]==g.shape[1] and P.shape[1]==P.shape[2]
    assert np.array_equal(g,g.T) and np.array_equal(P,P.swapaxes(1,2))
    ng,nt,nv = len(g)-1,len(P)-1,P.shape[1]-1
    regular=(0,"1.0001")
    across=(0,"1.0001")
    depth=(0,"1.0006")
    # Triangle bounds on the analytic graph, extended slightly past the mirrors.
    max_arg=rational("1.0002")
    max_cheb=[arb(1),max_arg]
    for k in range(2,ng+1):
        max_cheb.append(2*max_arg*max_cheb[-1]-max_cheb[-2])
    tail=sum(arb(abs(int(g[i,j])))*max_cheb[i]*max_cheb[j]/SCALE
             for i,j in np.ndindex(g.shape) if i or j)
    gmid=arb(int(g[0,0]))/SCALE
    assert gmid-tail > arb("0.28") and gmid+tail < arb("0.43")
    # For t>=0 one has hx >= g(0.5-g), and g is in [0.28,0.43].
    assert arb("0.43")*arb("0.07")>arb("0.030")
    a=max(4*ng,2*ng+nv+3)
    sharp_eps = 21/2**30  # exactly representable
    margins=prove_range(g,P,"lap_margins",(nt+4,a,a),(depth,regular,regular),
                        resolution=6,target=sharp_eps)
    f=prove_range(g,P,"face",(0,max(2*ng,ng+nv+2),max(2*ng,ng+nv+2)),
                  ((1,1),across,across))
    q=prove_range(g,P,"seam",(nt+2,0,ng+nv+2),(depth,(1,1),across))
    slope_seam=prove_range(g,P,"seam_slope",(nt+2,2*(ng+nv+3),ng+nv+2),
                           (depth,("0.9999","1.00005"),across),resolution=4)
    slope_face=prove_range(g,P,"face_slope",(nt+4,a,a),
                           (("0.9994","1.0006"),across,across),resolution=8,target=0.3203125)
    positive=prove_range(g,P,"positive",(nt,nv,nv),(depth,regular,regular),resolution=11)
    eps = rational("5.33e-8")
    flux_error = rational("6.5e-11")
    seam_error = rational("2.33e-10")
    seam_decay = rational("0.0137")
    assert positive[0] > rational("0.00378") and positive[1] < rational("0.06001")
    assert slope_face[0] > 0
    assert margins[0]>0 and arb(sharp_eps)<eps
    assert max(abs(f[0]), abs(f[1])) < flux_error * rational("0.030")
    assert max(abs(q[0]), abs(q[1])) < seam_error
    assert slope_seam[1] < -seam_decay

    eta = rational("4e-7")
    center = rational("0.05")
    face = rational("0.5")
    # Any positive transformed point and all points close to the cutoff have
    # X' >= 0.27. Bound both other coordinate ratios by their mirror value.
    seam_motion = center*eta / ((1-eta)*rational("0.27"))
    assert (1+seam_motion)**2 < rational("1.0001")
    assert 1-seam_motion > rational("0.9999") and 1+seam_motion < rational("1.00005")
    face_motion = (face-center)*eta/(1-eta)
    assert (1+eta)*(face+face_motion) < rational("0.501")
    assert face_motion / rational("0.07") < rational("0.0006")
    assert (rational("0.25")*(face-center)-slope)*eta > slope*eps + (1+eta)*flux_error
    assert seam_decay*center*eta/rational("0.501") > seam_error

    # Shifted Chebyshev evaluation with exact endpoint W=0.
    meridian = [sum((-1)**j*int(g[i,j]) for j in range(len(g))) for i in range(len(g))]
    def at_diagonal(radius, scale, center=center):
        x = radius/arb(2).sqrt()
        xprime = center+(x-center)/scale
        v = (x/(x+center*(scale-1)))**2
        a, b = arb(0), arb(0)
        for coeff in meridian[:0:-1]:
            a, b = arb(coeff)+2*(2*v-1)*a-b, a
        graph = ((2*v-1)*a-b+meridian[0])/SCALE
        return xprime-graph
    rlower, rupper = rational("0.488491403"), rational("0.488491767")
    # Strict interior of the upper comparison's zero set and positivity of the lower one.
    assert at_diagonal(rlower, 1-eta) < 0 and at_diagonal(rupper, 1+eta) > 0
    print("True face-diagonal radius in (0.488491403, 0.488491767).")

    def angular_norm(c):
        return sum(arb(abs(int(c[i,j])))*max_cheb[i]*max_cheb[j]/SCALE
                   for i,j in np.ndindex(c.shape))
    graph_lipschitz = sum(angular_norm(exact_derivative(g,k,1)) for k in (0,1))
    assert graph_lipschitz < rational("0.248")
    # Test at X=g(V,W) +/- delta. Each test point has X in (0.279,0.431).
    # V'=V/(1+center*(scale-1)/X)^2, likewise for W.
    ratio_change = center*eta / rational("0.279")
    squared_motion = 1/(1-ratio_change)**2-1
    delta = rational("2.1e-7")
    assert (rational("0.431")-center)*eta/(1-eta) + graph_lipschitz*squared_motion < delta
    assert arb(3).sqrt()*delta < rational("3.64e-7")
    print("Both graph and true radial boundary differ by <3.64e-7 on every ray.")
    print("Sum of angular derivative norms <",float(graph_lipschitz.upper()))

    # The same potential supplies a closer comparison when the flux and
    # normalized Laplacian bounds are both used before clearing denominators.
    c, move = rational("0.118"), rational("7.4e-8")
    assert (rational("0.3203125")*(face-c)-slope)*move > slope*sharp_eps+(1+move)*flux_error
    assert seam_decay*c*move/rational("0.501") > seam_error
    assert c*move/(1-move)<center*eta/(1-eta)
    assert (face-c)*move/(1-move)<face_motion
    best_lo,best_hi=rational("0.488491555"),rational("0.488491616")
    assert at_diagonal(best_lo,1-move,c)<0 and at_diagonal(best_hi,1+move,c)>0
    print("Sharper true face-diagonal radius in (0.488491555, 0.488491616).")
    da = (rational("0.431")-c)*move/(1-move)
    angular_change = (1-c*move/rational("0.279"))**-2-1
    assert da+graph_lipschitz*angular_change < rational("4.0e-8")
    print("Uniform radial difference from the chamber polynomial < 6.93e-8.")
    assert arb(3).sqrt()*rational("4e-8")<rational("6.93e-8")


if __name__=="__main__":
    check()
