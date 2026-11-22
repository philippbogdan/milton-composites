"""Finite certificate for the high-bulk spatial strip, using the two planar seeds."""
from fractions import Fraction as Q
from pathlib import Path
from sections import extruded, isotropic, isotropic_bound, matrix_grain, shifted, stack

# The grid proof checks these very bounds, listed in millionths, at fractions in tenths.
table = Path(__file__).resolve().parents[1]/'p14planar'/'seed-bounds.txt'
SEEDS = []
for line in table.read_text().splitlines():
    share, z, B, C, D = map(int,line.split())
    SEEDS.append((Q(share,10), *(Q(v,10**6) for v in (z,B,C,D))))
assert [row[0] for row in SEEDS] == [Q(1,2),Q(3,5)]


def fourth_statistic(h):
    energies = []
    for a,z,B,C,D in SEEDS:
        A = (1-a)*z
        if h <= a:
            c = h/a
            value = c*c*A+2*c*(1-c)*B+(1-c)**2*C
        else:
            c = (1-h)/(1-a)
            value = c*c*((1-c)*D+c*a*A)/h
        energies.append(value)
    return max(energies)/(1-h)


def plane_shear(h, k, m, n):
    p, z, delta = 1-h, fourth_statistic(h), n-m
    a, R = 1/(k+m), 1/m
    g, c = (a+R)/2, (R-a)/2
    den = 1+(1+p)*g*delta+p*a*R*delta**2
    base = m+h*delta*(1+g*delta)/den
    radius = h*p*c*c*abs(delta)**3*max(1,n/m)*(1-z)/den**2
    return base-radius if delta > 0 else base+radius


def endpoint(matrix, core, steps):
    k, m = matrix
    l, n = core
    solid0 = isotropic(3,k,m)
    S = m
    for j in range(1,steps+1):
        x, b = Q(j,2*steps), Q(j-1,2*steps)
        w = (x-b)/(1-b)
        grain = isotropic(3,shifted(b,l,k,4*m/3),S)
        for i in (2,1,0):
            r = b if i == 2 else x
            h = (1+2*r)/3
            P = plane_shear(h,k+m/3,m,n)
            stop = extruded(i,h,matrix,core,P)
            if i == 1:
                stop = stack(0,(1+b+x)/(3*h),stop,solid0)
            grain = stack(i,w,stop,grain)
        K = shifted(x,l,k,4*m/3)
        assert all(sum(row) == 3*K for row in grain[0])
        S = isotropic_bound(grain,n>m)
    return S

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    phases = [(Q(500),Q(1)),(Q(625),Q(5,4))]
    low,high = phases
    lower = endpoint(low,high,256)
    upper = endpoint(high,low,256)
    assert lower == Q(1119441455156,10**12)
    assert upper == Q(1119418144104,10**12)
    K0,M0,_,_ = matrix_grain(3,low,high)
    K1,M1,_,_ = matrix_grain(3,high,low)
    assert (K0,K1) == (Q(1879500,3383),Q(376125,677))
    assert M0 < Q('1.11941936') < Q('1.11942636') < lower
    assert upper < Q('1.11941936') < Q('1.11942636') < M1
    print('High-bulk spatial section verified in rational arithmetic.')
