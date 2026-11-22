"""Exact bulk sections. All moduli and all certificate operations are rational."""
from fractions import Fraction as Q
from itertools import combinations


def shifted(f, a, b, shift):
    return 1 / (f / (a + shift) + (1-f) / (b + shift)) - shift


def matrix_grain(d, matrix, core):
    k, m = matrix
    l, n = core
    f = Q(1, 2)
    w = Q(2, d+2)
    b = Q(2*(d-1), d)*m

    def shear(gamma):
        return m + f*(n-m)/(1+(1-f)*(n-m)*gamma)

    g1, g2 = 2/(d*(k+b)), 2/(d*m)
    a, z = shear(g1), shear(g2)
    return (shifted(f, l, k, b), shear(w*g1+(1-w)*g2),
            1/(w/a+(1-w)/z), w*a+(1-w)*z)


def check_short_sections():
    for d, hi, lo, data in [
        (2, (Q(3), Q(2)), (Q(7), Q(1)),
         ('13/3','31/7','25/18','57/41','46/33','200/143')),
        (3, (Q(1,2), Q(3,2)), (Q(3), Q(1)),
         ('46/37','4/3','1371/1120','71/58','333/272','1139/930')),
    ]:
        K0, M0, H0, _ = matrix_grain(d,lo,hi)
        K1, M1, _, A1 = matrix_grain(d,hi,lo)
        assert (K0,K1,A1,M0,M1,H0) == tuple(map(Q,data))
        assert A1 < M0 < M1 < H0 and K0 < K1


def isotropic(d, bulk, shear):
    N = [[bulk - Q(2,d)*shear + (2*shear if i == j else 0)
          for j in range(d)] for i in range(d)]
    return N, {ij: shear for ij in combinations(range(d), 2)}


def stack(axis, w, first, second):
    """Orthotropic rank-one laminate; normal block in diagonal-strain coordinates."""
    A, a = first
    B, b = second
    d = len(A)
    keep = [i for i in range(d) if i != axis]
    r = 1-w
    c1, c2 = A[axis][axis], B[axis][axis]
    pivot = 1/(w/c1+r/c2)
    N = [[None]*d for _ in range(d)]
    N[axis][axis] = pivot
    for i in keep:
        N[i][axis] = N[axis][i] = pivot*(w*A[i][axis]/c1+r*B[i][axis]/c2)
    for i in keep:
        for j in keep:
            N[i][j] = (w*(A[i][j]-A[i][axis]*A[j][axis]/c1)
                       +r*(B[i][j]-B[i][axis]*B[j][axis]/c2)
                       +N[i][axis]*N[j][axis]/pivot)
    shear = {ij: (1/(w/a[ij]+r/b[ij]) if axis in ij else w*a[ij]+r*b[ij])
             for ij in a}
    return N, shear


def isotropic_bound(grain, lower):
    N, shear = grain
    d = len(N)
    modes = Q(d*(d+1),2)-1
    # Trace on the deviators is tr N - 1^T N 1/d plus the off-diagonal trace.
    if lower:
        # Inverse of the positive definite normal block by rational elimination.
        B = [row[:] + [Q(i == j) for j in range(d)] for i,row in enumerate(N)]
        for j in range(d):
            pivot = B[j][j]
            assert pivot > 0
            B[j] = [v/pivot for v in B[j]]
            for i in range(d):
                if i != j:
                    s = B[i][j]
                    B[i] = [u-s*v for u,v in zip(B[i],B[j])]
        N = [row[d:] for row in B]
        offdiag = sum(1/(2*v) for v in shear.values())
    else:
        offdiag = 2*sum(shear.values())
    tr = sum(N[i][i] for i in range(d)) - sum(map(sum,N))/d + offdiag
    value = modes/(2*tr) if lower else tr/(2*modes)
    # Round after every completed step in the appropriate direction.
    scale = 10**12
    num = value.numerator*scale
    return Q(num//value.denominator if lower else -(-num//value.denominator),scale)


def extruded(polar, h, matrix, core, plane_shear):
    k, m = matrix
    l, n = core
    A0, A1 = k+m/3, l+n/3
    B0, B1 = k-2*m/3, l-2*n/3
    C0, C1 = k+4*m/3, l+4*n/3
    t = h*(1-h)/((1-h)*A1+h*A0+m)
    A = (1-h)*A0+h*A1-t*(A1-A0)**2
    B = (1-h)*B0+h*B1-t*(A1-A0)*(B1-B0)
    C = (1-h)*C0+h*C1-t*(B1-B0)**2
    G = m+h*(n-m)/(1+(1-h)*(n-m)/(2*m))
    N = [[C if i == j == polar else B if polar in (i,j) else
          A + (plane_shear if i == j else -plane_shear)
          for j in range(3)] for i in range(3)]
    return N, {ij: G if polar in ij else plane_shear
               for ij in combinations(range(3),2)}


def staircase(matrix, core, steps):
    k, m = matrix
    l, n = core
    lower = n > m
    plane_matrix = (k+m/3, m)
    plane_core = (l+n/3, n)
    pure0, pure1 = isotropic(2,*plane_matrix), isotropic(2,*plane_core)
    plane = [m]
    # Grid 1/(3*steps) covers the transverse fractions (1+2*x)/3
    # needed by the spatial grid 1/(2*steps).
    for j in range(1,2*steps+1):
        x, b = Q(j,3*steps), Q(j-1,3*steps)
        w = (x-b)/(1-b)
        grain = isotropic(2,shifted(b,plane_core[0],plane_matrix[0],m),plane[-1])
        for i in (1,0):
            h = (1+(b if i == 1 else x))/2
            stop = stack(1-i,h,pure1,pure0)
            grain = stack(i,w,stop,grain)
        K = shifted(x,plane_core[0],plane_matrix[0],m)
        assert all(sum(row) == 2*K for row in grain[0])
        plane.append(isotropic_bound(grain,lower))

    solid0 = isotropic(3,k,m)
    S = m
    for j in range(1,steps+1):
        x, b = Q(j,2*steps), Q(j-1,2*steps)
        w = (x-b)/(1-b)
        grain = isotropic(3,shifted(b,l,k,4*m/3),S)
        for i in (2,1,0):
            r = b if i == 2 else x
            h = (1+2*r)/3
            index = h*(3*steps)
            assert index.denominator == 1
            stop = extruded(i,h,matrix,core,plane[int(index)])
            if i == 1:
                y = (1+b+x)/3
                stop = stack(0,y/h,stop,solid0)
            grain = stack(i,w,stop,grain)
        K = shifted(x,l,k,4*m/3)
        assert all(sum(row) == 3*K for row in grain[0])
        S = isotropic_bound(grain,lower)
    return S


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    check_short_sections()
    steps = 256
    soft = (Q(8),Q(1))
    hard = (Q(2),Q(2))
    lo = staircase(soft, hard, steps)
    hi = staircase(hard, soft, steps)
    assert lo == Q(1423161638739, 10**12) and hi == Q(1421569435537, 10**12)
    assert lo > Q('1.423160') and hi < Q('1.421570')
    K0,M0,_,_ = matrix_grain(3,soft,hard)
    K1,M1,_,_ = matrix_grain(3,hard,soft)
    assert (K0,K1) == (Q(68,19),Q(88,23))
    assert (M0,M1) == (Q(24,17),Q(87,61))
    assert M0 < Q('1.421570') < Q('1.423160') < M1
    print('Three full bulk sections verified in rational arithmetic.')
