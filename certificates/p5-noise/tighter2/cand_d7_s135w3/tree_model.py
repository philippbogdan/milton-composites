"""Convert a fitted tree to a reproducible finite laminate and its affine energy form."""
import argparse
import numpy as np


def freeze(params):
    m=len(params)//2; count=2*m+1
    levels=(m+1).bit_length()-1
    frac=np.ones(count)*.5
    angle=np.zeros(count)
    for k in range(levels):
        width=2**k
        at=2*width-1
        orig=slice(width-1,2*width-1)
        for j in range(2):
            pos=slice(at+j*width,at+(j+1)*width)
            frac[pos]=params[:m][orig]
            angle[pos]=(-1 if j else 1)*params[m:][orig]
    return (np.rint(frac*1.e10).astype(np.int64),
            np.rint(np.column_stack((np.cos(angle),np.sin(angle)))*1.e10).astype(np.int64))


def stiffness(fraction,normal):
    f=fraction/1.e10
    normals=normal/np.linalg.norm(normal.astype(float),axis=1)[:,None]
    n=len(f)
    p=np.ones(2*n+1)
    for i in range(n):
        p[2*i+1]=p[i]*f[i]; p[2*i+2]=p[i]*(1-f[i])
    gx=np.zeros((n+1,n+2)); gy=gx.copy()
    gx[:,-2]=gy[:,-1]=np.sqrt(p[n:])
    for k in range(n+1):
        child=n+k
        while child:
            j=(child-1)//2
            sign=1 if child==2*j+1 else -1
            sib_fraction=1-f[j] if sign==1 else f[j]
            h=sign*np.sqrt((p[n+k]/p[child])*sib_fraction)
            gx[k,j],gy[k,j]=h*normals[j]
            child=j
    out=[]
    for px,py in ((gx[::2],gy[::2]),(gx[1::2],gy[1::2])):
        off=px.T@py
        out.extend((px.T@px,off+off.T,py.T@py))
    return np.array(out)


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('file');ap.add_argument('out')
    args=ap.parse_args()
    frac,normal=freeze(np.load(args.file)['params'])
    coeff=stiffness(frac,normal)
    print('identity error',np.linalg.norm(coeff[[0,2,3,5]].sum(axis=0)-np.eye(len(frac)+2)))
    np.savez(args.out,frac=frac,normal=normal,coeff=coeff)
