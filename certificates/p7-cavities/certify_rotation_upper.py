# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy", "python-flint>=0.7"]
# ///
"""Bound the exact in-plane curvature by the maximum principle for a displaced rotation."""
import ctypes
from pathlib import Path
import subprocess
import tempfile
import numpy as np
from flint import arb, ctx
from certify_physical_obstacle import DATA, SCALE, exact_derivative, rational

HERE = Path(__file__).resolve().parent
A, TOP, SIDE = 0.366, 0.530, 0.065
ctx.prec = 130


def real_norm(c, bases):
    return sum(arb(abs(int(c[idx])))/SCALE
               * np.prod([bases[j][k] for j,k in enumerate(idx)],dtype=object)
               for idx in np.ndindex(c.shape))


def chebs(t, n):
    vals = [arb(1),t]
    for j in range(2,n):
        vals.append(2*t*vals[-1]-vals[-2])
    return vals


class Values:
    def __init__(self, directory, sharp=False):
        self.sharp = sharp
        so = Path(directory)/"values.so"
        subprocess.run(["cc","-O3","-std=c11","-ffp-contract=off","-fno-fast-math","-fPIC","-shared",
                        str(HERE/"rotation_values.c"),"-lm","-o",str(so)],check=True)
        lib = ctypes.CDLL(str(so))
        self.fn=lib.values
        ptr=np.ctypeslib.ndpointer(dtype=np.float64,flags="C_CONTIGUOUS")
        idxptr=np.ctypeslib.ndpointer(dtype=np.int32,flags="C_CONTIGUOUS")
        self.fn.argtypes=[ctypes.c_size_t,ptr,ptr,ptr,ctypes.c_int,ptr,ctypes.c_size_t,idxptr,ptr,ptr,ptr]
        self.fn.restype=None
        data=np.load(DATA,allow_pickle=False)
        g,P=data["g"].astype(object),data["P"].astype(object)
        self.g=np.ascontiguousarray(g.astype(float)/SCALE)
        cut=1<<20
        inds = np.nonzero(np.abs(P)>=cut)
        self.indices=np.ascontiguousarray(np.column_stack(inds),dtype=np.int32)
        self.p=np.ascontiguousarray(P[inds].astype(float)/SCALE)
        ext=chebs(rational("1.0013"),23)
        assert max(ext)<2 and len(self.p)<4000
        U=[arb(1),2*rational("1.0013")]
        for j in range(2,22):
            U.append(2*rational("1.0013")*U[-1]-U[-2])
        assert max(U)<30
        # In the forward recurrence, <= 10 unit roundoffs per step, propagated
        # by U_j. The doubled input change from forming 2s-1 is included.
        assert arb(2)**-52*(10*22*30+22*30*2)<rational("2e-12")
        bases=[chebs(rational("1.00121"),18)]+[chebs(rational("1.00021"),22)]*2
        assert arb(sum(abs(int(v)) for v in g.flat))/SCALE < rational("0.43")
        assert arb(sum(abs(int(v)) for v in P.flat))/SCALE < rational("0.062")
        deriv=[real_norm(exact_derivative(P,i,1),bases) for i in range(3)]
        assert sum(deriv) < rational("0.6")
        omitted=P.copy()
        omitted[inds]=0
        tail=real_norm(omitted,bases)
        assert tail < rational("1e-9")
        # In the angular tables every true value is <1.11. Two table errors, the
        # coefficient conversion and the 18-term row contractions enter g.
        assert max(bases[1]) < rational("1.11")
        ge = rational("0.43")*(2*rational("1.111")*rational("2e-12")
                               + 160*arb(2)**-52) + rational("0.248")*rational("2e-12")
        assert ge < rational("5e-12")
        te=(ge + rational("3e-13"))/rational("0.06999") + 4*arb(2)**-52
        assert te < rational("1e-10")
        perror = tail + rational("0.6")*te + rational("0.6")*rational("2e-12")
        perror += rational("0.062")*(12*rational("2e-12")+8*(len(self.p)+10)*arb(2)**-52)
        assert perror < rational("1.2e-9")
        # Each comparison is evaluated on the positive part. |dt|<1e-10,
        # |dP|<1.2e-9 and the errors of the Cartesian gap are <6e-12.
        self.pe=1.2e-9

    def __call__(self,x,u,z,upper):
        args=[np.ascontiguousarray(v,dtype=np.float64) for v in np.broadcast_arrays(x,u,z)]
        v,gap=np.empty_like(args[0]),np.empty_like(args[0])
        self.fn(v.size,*args,int(upper) + 2*int(self.sharp),self.g,len(self.p),self.indices,self.p,v,gap)
        t=np.minimum(1.001,np.maximum(0,gap+6e-12)/.06999)
        err=1.01*(self.pe*t*t+1.4e-11*t+1e-20)
        return (v+err if upper else np.maximum(0,v-err)),gap

    def interval(self,x,u,z):
        return self(x,u,z,False)[0],self(x,u,z,True)[0]


def stencil(vals, x,u,z, direction, second=False):
    h=.006 if second else .004
    offsets, nums=((-2,-1,0,1,2),(-1,16,-30,16,-1)) if second else ((-2,-1,1,2),(1,-8,8,-1))
    lower,upper=0.,0.
    for j,c in zip(offsets,nums):
        lo,hi=vals.interval(x+(j*h if direction=="x" else 0),u+(j*h if direction=="u" else 0),z)
        lower=lower+c*(lo if c>0 else hi)
        upper=upper+c*(hi if c>0 else lo)
    lower/=12*h**(2 if second else 1)
    upper/=12*h**(2 if second else 1)
    # The axis Taylor coefficients of the harmonic directional Hessian about
    # the center have magnitude <= (2j+1)/(2D^j) for j>=1, since 0<=H<=1.
    ratio=rational("0.006" if second else "0.004")/rational("0.040")
    j0=4 if second else 3
    def term(j):
        co=(2**(j+2)+(16 if second else 8))*arb(2)/12
        return co*(2*j+1)/(2*(j+1)*(j+2))*ratio**j*(1 if second else rational("0.004"))
    e=sum(term(j) for j in range(j0,40,2))+term(41 if not second else 40)/(1-4*ratio**2)
    e=float(e.upper())*1.000001+1e-9
    return lower-e,upper+e


def top_face(v):
    assert rational("0.530") - rational("0.488491767") > rational("0.040")
    # D=0.040 is below TOP-R; reflections at z=0 and z=1/2 preserve harmonic
    # second derivatives on the lift.
    u,z=np.meshgrid(np.arange(66)/1000,np.arange(501)/1000,indexing="ij")
    dx,_=stencil(v,TOP,u,z,"x")
    _,du=stencil(v,TOP,u,z,"u")
    split=8
    _,duu=stencil(v,TOP,u[:split+1],z[:split+1],"u",second=True)
    # Tensor piecewise linear interpolation: h^2/8 per variable, times
    # 1.5/D for a second derivative of Theta_x and 5/D^2 for Theta_uu.
    small=(dx[:split+1].min(axis=0)-(TOP-A)*duu.max(axis=0)).min()
    small-= .001**2/4*(1.5/.040 + (TOP-A)*5/.040**2)+1e-9
    # At larger u interpolate the harmonic rotation in the real cross-section.
    raw=(u[split:]*dx[split:]-(TOP-A)*du[split:]).min()
    raw-=.001**2/4*(2+(SIDE+TOP-A)*1.5/.040)+1e-9
    print("lower top margins for J/u and J",small,raw,flush=True)
    assert small>0 and raw>0


def side_face(v):
    step=.06
    x0,z0=np.meshgrid(np.arange(20),np.arange(48),indexing="ij")
    x0,z0=x0.ravel(),z0.ravel()
    nx,nz=20,48
    for level in range(14):
        X=A+(TOP-A)*x0/nx
        Z=.5*z0/nz
        hx,hz=(TOP-A)/nx,.5/nz
        X1,Z1=A+(TOP-A)*(x0+1)/nx,.5*(z0+1)/nz
        Xmid,Zmid=(X+X1)/2,(Z+Z1)/2
        def back(x):
            return x-step*SIDE, SIDE+step*(x-A)
        U,gap=v(*back(X1),Z1,True)
        # Both unrotated horizontal coordinates of A and its backwards point
        # increase with x, and Theta increases in each positive cube coordinate.
        inside=gap < -7e-12
        L=v(X,SIDE,Z,False)[0]
        direct=L>U+1e-13
        # The gradient of the true potential is 1-Lipschitz. Phi_u=0 on u=0.
        Lmid=v(Xmid,SIDE,Zmid,False)[0]
        Umid=v(*back(Xmid),Zmid,True)[0]
        d=np.hypot(SIDE,X1-A)
        variation=step*(d*hz+(d+SIDE+step*(X1-A))*hx)/2
        smooth=Lmid-Umid>variation+1e-13
        left=~(inside|direct|smooth)
        print("side refinement",level,"closed",int(np.count_nonzero(~left)),"open",int(np.count_nonzero(left)),flush=True)
        if not left.any(): return
        x0=np.repeat(2*x0[left],4)+np.tile([0,0,1,1],np.count_nonzero(left))
        z0=np.repeat(2*z0[left],4)+np.tile([0,1,0,1],np.count_nonzero(left))
        nx*=2; nz*=2
    raise ArithmeticError("side unresolved")


def check():
    with tempfile.TemporaryDirectory(dir=HERE) as directory:
        values=Values(directory)
        top_face(values)
        side_face(values)
    assert 1/(rational("0.488491403")-rational("0.366")) < rational("8.17")
    print("True in-plane curvature < 8.17.")


if __name__=="__main__":
    check()
