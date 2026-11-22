"""Exact share checks and direct tensor iteration for RECYCLED_UPPER.md."""

from fractions import Fraction as Q
from math import sqrt

import numpy as np
import sympy as sp

from check_differential_band import Interval, SCALE, interval


def base(r):
    h = 3*r-Q(1, 4)
    t = 1-h
    delta = t-h
    w, d = h-r, 2*r-h
    n, a_norm = (1-r)*w, d*delta
    a = r*delta/(2*t-r)
    p = h-a
    c = 1+h-2*r-p
    ell_norm = n+t*w*(1-w/p)
    x = (1-r)*a
    y = c*h-ell_norm-x
    return h, t, delta, w, d, n, a_norm, a, p, c, ell_norm, x, y


def first_data(r):
    h,t,delta,w,d,n,big,a,p,c,ell_norm,x,y = base(r)
    remaining = Q(3,4)*h-big-n
    tau = (p-w)/d
    normal = c*h-big-w*(t+a)
    return remaining, tau, normal


def second_data(r, root):
    h,t,delta,w,d,n,big,a,p,c,ell_norm,x,y = base(r)
    excess = big-n
    m, coeff = 1-r+delta, 2*w/r-1
    gamma = (-coeff*excess+root(coeff*coeff*excess*excess+4*m*w*d*excess/r))/(2*m)
    k, ell = r-gamma, w+gamma
    e = w*(1-w)-(k-w)*excess/gamma
    j = (1-r)*ell
    small = (k-w)*delta
    g = gamma/d
    zz = (w*((1-k)*r-(1-g)*e)+(r-w)*t*ell)/r
    low = n+t*w*gamma/ell
    normal = (c*h-low)/2
    return gamma,k,ell,e,j,small,g,zz,low,normal


def certificate():
    r = sp.symbols("r")
    h,t,delta,w,d,n,big,a,p,c,ell_norm,x,y = base(r)
    excess = big-n
    cubic = 672*r**3-520*r**2+96*r-5
    eta_poly = 896*r**3-656*r**2+112*r-5
    assert sp.cancel(ell_norm-big+cubic/(8*(10*r-1))) == 0
    assert sp.cancel(excess-(2*r-1)*(32*r-5)/8) == 0
    gc = w*excess/(t*w-excess)
    test = (1-r+delta)*gc**2 + (2*w/r-1)*excess*gc-w*d*excess/r
    exact = (-3*(2*r-1)*(8*r-1)**2*(12*r-5)*(32*r-5)*eta_poly
             /(128*r*(224*r**2-136*r+15)**2))
    assert sp.cancel(test-exact) == 0
    switch = Q(761, 5000)
    intervals = [(Q(1477,10000),switch), (switch,Q(15257,100000))]
    # The only tests vanishing inside these enlarged intervals are handled
    # by the two cubic identities and the isolating signs.
    for poly, (u,v) in zip([cubic,eta_poly],intervals):
        assert poly.subs(r,u) > 0 > poly.subs(r,v)
        xvar = sp.symbols("x")
        tr = sp.Poly(sp.cancel((1+xvar)**3*poly.subs(r,(u+v*xvar)/(1+xvar))),xvar)
        flags = [sp.sign(z) for z in tr.all_coeffs() if z != 0]
        assert sum(a0 != a1 for a0,a1 in zip(flags,flags[1:])) == 1

    for branch, (u,v) in enumerate(intervals):
        count = 0
        worst = SCALE
        for left in range(interval(u).lo,interval(v).hi,SCALE//10**6):
            s = Interval(left,min(left+SCALE//10**6,interval(v).hi))
            h,t,delta,w,d,n,big,a,p,c,ell_norm,x,y = base(s)
            common = [delta,w,d,a,p-w,s-p,ell_norm-n,big-n]
            if branch == 0:
                remaining,tau,normal = first_data(s)
                tests = common + [remaining, normal-y, x-normal, normal-tau*remaining,
                                  tau*remaining+(1-tau)*s*(1-s)-normal]
            else:
                gam,k,ell,e,j,small,g,zz,low,normal = second_data(s,lambda z:z.sqrt())
                tests = common + [k-h/2,p-k,ell,e,w*(1-w)-e,j-small,zz-j,
                                  low-(Q(3,4)*h-big)/2,normal-y,x-normal,
                                  t*w-(big-n),ell_norm-low]
            assert min(item.lo for item in tests) > 0, (branch,s,tests)
            worst = min(worst,*(item.lo for item in tests))
            count += 1
        print("Branch",branch+1,"certified boxes",count,"minimum strict guard",worst/SCALE)


def rotate(k, i, j):
    axes = [0,1,2]
    axes[i],axes[j] = axes[j],axes[i]
    return k[:,axes]


def mix(i, *plies):
    shares = [a for a,_ in plies]
    assert min(shares) >= -1e-11 and abs(sum(shares)-1) < 1e-11
    k = sum(a*b for a,b in plies)
    k[:,i] = 1/sum(a/b[:,i] for a,b in plies)
    return k


def pair(i,s,a,b):
    return mix(i,(s,a),(1-s,b))


def recurse(r, depths):
    h,t,delta,w,d,n,big,a,p,c,ell_norm,xx,yy = base(r)
    f = .75
    x,y,z = range(3)
    ratio = np.array([0.1,2.,10.,1+2j])
    phase1 = np.repeat(ratio[:,None],3,axis=1)
    phase2 = np.ones_like(phase1)
    def simple(i, share):
        return pair(i,share,phase1,phase2)
    def kblock(i,j,l, b1,b2):
        # K_i(b1,b2) in axis order (i,j,l).
        row = mix(l, ((h-b2)/h,simple(i,t)), (b2*delta/(h*t),simple(j,t)),
                  (b2/t,phase2))
        return pair(j,(b1+b2-h)/b2,row,simple(i,t))
    def gblock(i,j,l,center,m0,n0,e0):
        first = pair(l,e0/(m0*(1-m0)),simple(j,1-m0),simple(i,1-m0))
        second = pair(j,e0/(n0*(1-n0)),simple(l,1-n0),simple(i,1-n0))
        return pair(i,(n0-center)/(n0-m0),first,second)

    real_lower = pair(x,w/p,simple(y,1-r),kblock(x,y,z,r,p))
    high = kblock(z,x,y,r,r)
    s = ratio[:,None] - 1
    if r <= 761/5000:
        remaining,tau,normal = first_data(r)
        low = n
        split = (normal-tau*remaining)/((1-tau)*r*(1-r))
        at_low = pair(z,split,simple(y,1-r),simple(x,1-r))
        q = np.array([remaining,big,n])
        def finish(k):
            return rotate(k,y,z)
    else:
        gam,k,ell,e,j,small,g,zz,low,normal = second_data(r,sqrt)
        c1 = pair(y,w/r,gblock(x,y,z,k,w,r,e),kblock(y,x,z,k,r))
        c2 = pair(x,(j-small)/(zz-small),c1,rotate(c1,y,z))
        mu = (k-ell)/(r-ell)
        m = rotate(pair(z,1-mu,simple(y,1-r),c2),x,y)
        raw = pair(y,w/ell,m,kblock(y,x,z,r,k))
        at_low = pair(z,.5,raw,rotate(raw,x,y))
        initial = (f*h-big)/2
        zs = (low-initial)/(big-initial)
        tau = (p-k)/(r-k)
        q = np.array([(f*h-low)/2,(f*h-low)/2,low])
        def finish(mat):
            iso_xy = pair(z,.5,mat,rotate(mat,x,y))
            selected = pair(x,zs,iso_xy,rotate(iso_xy,y,z))
            return pair(z,.5,selected,rotate(selected,x,y))
    real_lower = pair(z,(normal-yy)/(xx-yy),real_lower,rotate(real_lower,x,y))
    real_share = (big-low)/(ell_norm-low)
    final_share = w/a
    def cycle(ghost):
        virtual = pair(z,tau,ghost,at_low)
        joined = pair(x,real_share,real_lower,virtual)
        return finish(pair(z,final_share,joined,high))
    ideal = (1+(f+r)*s+q*s*s)/(1+r*s)
    assert np.max(abs(cycle(ideal)/ideal-1)) < 1e-12
    mat = simple(x,f)
    results = []
    for depth in range(1,max(depths)+1):
        mat = cycle(mat)
        if depth in depths:
            results.append(np.max(abs(mat/ideal-1)))
    print("r",r,"virtual share",final_share*(1-real_share)*tau,"errors",results)
    assert results[-1] < 1e-7 and results[-1] < results[0]


if __name__ == "__main__":
    certificate()
    for choice in (.148,.15,.1522,.1524,.15256):
        recurse(choice,(1,10,140))
