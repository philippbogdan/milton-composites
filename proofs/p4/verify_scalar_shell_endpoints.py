"""Sharp endpoint screens for a pure core and an arbitrary physical scalar shell."""

from fractions import Fraction as Q
from math import comb

import sympy as sp


def bisect(row):
    left,right=[],[]
    while row:
        left.append(row[0])
        right.append(row[-1])
        row=[(a+b)/2 for a,b in zip(row,row[1:])]
    return left,right[::-1]


def sign_certificate(poly):
    x,t=poly.gens
    a,b=poly.degree(x),poly.degree(t)
    power={(i,j):Q(c) for (i,j),c in poly.terms()}
    control=[[sum(v*Q(comb(i,k),comb(a,k))*Q(comb(j,l),comb(b,l))
                  for (k,l),v in power.items() if k<=i and l<=j)
              for j in range(b+1)] for i in range(a+1)]
    todo=[(control,0)]
    pieces=0
    while todo:
        box,depth=todo.pop()
        if all(min(row)>=0 for row in box):
            pieces+=1
            continue
        assert depth<46
        if depth%2==0:
            sides=list(zip(*(bisect(list(col)) for col in zip(*box))))
            children=[list(zip(*side)) for side in sides]
        else:
            children=list(zip(*(bisect(list(row)) for row in box)))
        todo.extend((side,depth+1) for side in children)
    return pieces


def certify(max_shell,core_weight,shell_weight,score):
    x,t=sp.symbols("x t")
    u=max_shell*x
    q=(1-u+2*t)/3
    p=(sp.Rational(1,2)-u)/(1-u)
    high=u-u*(1-u)/(3*q)
    low=1-u-u*(1-u)/(3*(1-q))
    H=high*(1+2*p+2*(1-p)*high)/(1-p+(2+p)*high)
    L=2*(1-p)*low/(2+p)
    diff=sp.factor(25*score-core_weight*H-shell_weight*L)
    num,den=diff.as_numer_denom()
    # q and 1-q, both coating denominators, and 1-u are positive in the
    # nondegenerate domain; orient the common denominator using its center.
    if den.subs({x:sp.Rational(1,2),t:sp.Rational(1,2)})<0:
        num=-num
        den=-den
    pieces=sign_certificate(sp.Poly(num,x,t))
    denominator_pieces=sign_certificate(sp.Poly(den,x,t))
    print(f"Shell fraction <= {max_shell}, weights {core_weight},{shell_weight}, score <= {score}: "
          f"{pieces} numerator and {denominator_pieces} denominator pieces.")


def main():
    certify(Q(99,200),1,16,Q(32,125))
    cap=Q(77,300)-Q(71,10**7)
    for p,w1,w2 in ((Q(1,10000),1,16),(Q(3,20000),16,1)):
        certify((Q(1,2)-p)/(1-p),w1,w2,cap)
    for p,w1,w2,deficit in (
        (Q(1,6125),1,16,Q(117,10**7)), (Q(1,4130),16,1,Q(117,10**7)),
        (Q(14,10**7),1,16,Q(1005,10**10)), (Q(21,10**7),16,1,Q(1005,10**10)),
    ):
        certify((Q(1,2)-p)/(1-p),w1,w2,Q(77,300)-deficit)


if __name__=="__main__":
    main()
