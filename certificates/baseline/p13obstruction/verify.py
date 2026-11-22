"""Verify the two Hill-side projections, material block and separation exactly."""
import sympy as sp

s, t = sp.symbols("s t", real=True)
I = sp.eye(3)


def dev(E):
    return E - sp.trace(E)*I/3


def off_diagonal(i, j):
    E = sp.zeros(3)
    E[i,j] = E[j,i] = 1/sp.sqrt(2)
    return E


def wave_energy(W, E):
    H = s*sp.trace(W*E)*I + t*dev(W*E+E*W)
    return sp.expand(H[2,2]**2 + 2*H[0,2]**2 + 2*H[1,2]**2)


def verify():
    D1 = sp.diag(1,-1,0)/sp.sqrt(2)
    D2 = sp.diag(1,1,-2)/sp.sqrt(6)
    shear12, shear13, shear23 = [off_diagonal(i,j) for i,j in [(0,1),(0,2),(1,2)]]
    loads = [D1, D2, shear12, shear13, shear23]
    entries = [[t**2/2, t**2/6, t**2/2, (3*s+t)**2/9, 0],
               [(3*s-2*t)**2/9, 0, 0, t**2/2, t**2/2]]
    for W,row in zip([shear13,D1], entries):
        assert all(sp.expand(wave_energy(W,E)-entry)==0 for E,entry in zip(loads,row))

    marker = sp.diag(-1,-1,2)
    basis = [I/sp.sqrt(3),marker/sp.sqrt(6),shear13,shear23,D1,shear12]
    def crystal(E):
        return E+s*(sp.trace(E)*marker+sp.trace(marker*E)*I)+t*dev(marker*dev(E)+dev(E)*marker)
    matrix = sp.Matrix([[sp.trace(A*crystal(B)) for B in basis] for A in basis])
    expected = sp.diag(1,1+2*t,1+t,1+t,1-2*t,1-2*t)
    expected[0,1] = expected[1,0] = 3*sp.sqrt(2)*s
    assert (matrix-expected).applyfunc(sp.simplify) == sp.zeros(6)
    y1,y2 = [sp.Rational(6,5)*sum(row) for row in entries]
    data = {s:sp.Rational(1,10000),t:sp.Rational(1,50)}
    lower = (1-y2.subs(data)/sp.Rational(1041,1000))/2
    higher = (1-y1.subs(data)/sp.Rational(24,25))/2
    assert higher-lower == sp.Rational(1865119,166560000000) > sp.Rational(1,90000)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    verify()
