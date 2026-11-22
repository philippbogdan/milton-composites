"""Certify both planar density witnesses and the half-fraction physical strip."""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import subprocess
import tempfile

import numpy as np

HERE = Path(__file__).resolve().parent
N = 2048
H = 1 << 124
D = 1 << 55


def mul(a, b):
    vals = [x*y for x in a for y in b]
    return min(vals)//H, -((-max(vals))//H)


def add(a, b):
    return a[0]+b[0], a[1]+b[1]


def neg(a):
    return -a[1], -a[0]


def sqrt_half(a):
    return isqrt((a[0]*H)//2), isqrt((a[1]*H)//2)+1


def roots():
    one = (H, H)
    cosine = (0, 0)  # pi/2
    for j in range(2, N.bit_length()-1):
        sine = sqrt_half(add(one, neg(cosine)))
        cosine = sqrt_half(add(one, cosine))
    x, y = one, (0, 0)
    for j in range(N):
        out = []
        for lo, hi in (x,y):
            v = ((lo+hi)*D)//(2*H)
            assert max(abs(v*H-lo*D),abs(v*H-hi*D)) <= 2*H
            out.append(v)
        yield out
        x,y = add(mul(x,cosine),neg(mul(y,sine))), add(mul(x,sine),mul(y,cosine))


def physics(half_z):
    f = F(1,2)
    for k,m,l,n,bulk,lo in [(F(1),F(1),F(36,35),F(16,15),F(143,141),True),
                        (F(36,35),F(16,15),F(1),F(1),F(2216,2185),False)]:
        assert 1/(f/(l+m)+f/(k+m))-m == bulk
        a,b = 1/(k+m),1/m
        g,c,dd = (a+b)/2,(b-a)/2,n-m
        q = 1+(1+f)*g*dd+f*a*b*dd**2
        outside = m+f*dd*(1+g*dd)/q
        error = f*f*c*c*abs(dd)**3*(1-half_z)*max(1,n/m)/q**2
        inside = m+f*dd/(1+f*g*dd)
        L,U = F('1.0325242911'),F('1.0325242947')
        assert (inside<L<U<outside-error) if lo else (outside+error<L<U<inside)


def run_seed(executable, work, seed, bounds):
    dims=(114,199) if seed==5 else (56,99)
    dx,dy=dims
    name='density.npz' if seed==5 else 'density6.npz'
    with np.load(HERE/name,allow_pickle=False) as data:
        coeff=data['coeff']
    assert coeff.dtype==np.int64 and coeff.shape==(2,2*dx+1,2*dy+1)
    assert (coeff[:,dx,dy]==0).all()
    assert np.max(np.abs(coeff))<=2**41
    assert np.array_equal(coeff[0],coeff[0,::-1,::-1])
    assert np.array_equal(coeff[1],-coeff[1,::-1,::-1])
    with (work/'input').open('w') as out:
        print(seed,dx,dy,*bounds,file=out)
        for x,y in roots(): print(x,y,file=out)
        for i,j in np.ndindex(coeff.shape[1:]):
            print(int(coeff[0,i,j]),int(coeff[1,i,j]),file=out)
    with (work/'input').open('rb') as inp:
        subprocess.run([str(executable)],stdin=inp,check=True)


def main():
    if not __debug__:
        raise SystemExit("Run the certificate with Python assertions enabled.")
    rows = [list(map(int,line.split())) for line in (HERE/'seed-bounds.txt').read_text().splitlines()]
    assert [row[0] for row in rows] == [5,6]
    assert all(len(row)==5 and all(0<v<10**6 for v in row[1:]) for row in rows)
    with tempfile.TemporaryDirectory(dir=HERE) as tmp:
        work=Path(tmp)
        executable=work/'grid'
        cmd=['g++','-std=c++17','-O3',str(HERE/'grid.cpp'),'-o',str(executable)]
        subprocess.run(cmd,check=True)
        for seed, *bounds in rows:
            run_seed(executable, work, seed, bounds)
    physics(F(rows[0][1],10**6))


if __name__=='__main__':
    main()
