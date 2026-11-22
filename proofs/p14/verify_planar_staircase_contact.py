"""Exact crossed laminates with variable coating amounts near the planar bulk edge."""

import sympy as sp

from verify_planar_tangent_contact import compact


def staircase_arc(matrix, core, f, g, heights):
    """Isotropic K and (1/K+1/M)^2, using core-conditioned stage weights."""
    k,m = map(sp.sympify,matrix)
    l,n = map(sp.sympify,core)
    f,g = map(sp.sympify,(f,g))
    heights = tuple(map(sp.sympify,heights))
    a,w = 1/(k+m),1/m
    eta = w-a
    h,c = 1/(1/(l-k)+a),1/(n-m)+w
    lam = a*a*h*c/(eta*(2*c-eta-h*a*a))
    di = sp.diag(1/(l-k),1/(n-m),1/(n-m))
    def green(u,v):
        return sp.Matrix([[a,a*u,0],[a*u,w-eta*v,0],[0,0,w-eta*(1-v)]])
    def node(first,second,weight,sign):
        q1,z1,mu1=first
        q2,z2,mu2=second
        q=sp.cancel(1/(weight/q1+(1-weight)/q2))
        wave=green(sign,1)
        lhs,rhs=z1+q1*wave,z2+q2*wave
        jump=lhs-rhs
        middle=compact(((1-weight)*lhs+weight*rhs).inv())
        z=compact(weight*lhs+(1-weight)*rhs-weight*(1-weight)*jump*middle*jump-q*wave)
        mu=compact(weight*mu1+(1-weight)*mu2+(weight*q1+(1-weight)*q2-q)*wave)
        return q,z,mu
    def leaf(amount,u,v):
        mu=g*amount*green(u,v)
        return 1-g*amount,di+mu,mu

    # Heights are fractions of 1+lambda. At X=Y=1+lambda the sole
    # non-axial leaf has s=1, coating amount lambda and moments (0,0).
    current=leaf(lam,0,0)
    assert heights[-1] == 1
    for low, high in reversed(list(zip(heights,heights[1:]))):
        alpha=low/high
        current=node(current,leaf((1+lam)*high/2,1,1),alpha,-1)
        current=node(current,leaf((1+lam)*low/2,-1,1),alpha,1)
    q,z,mu=current
    correction=compact(f*green(0,sp.S.Half)-mu)
    tensor=compact(sp.diag(k,m,m)+(1-f)*(z+correction).inv())
    bulk,mix,first,second=tensor[0,0],tensor[0,1],tensor[1,1],tensor[2,2]
    bulk=sp.factor(bulk-mix**2/first)
    first=sp.factor(first-mix**2/(tensor[0,0]+second))
    return bulk,sp.factor((1/bulk+1/first)*(1/bulk+1/second)),(q,correction)


def contact_constants(matrix,core,f):
    k,m = map(sp.sympify,matrix)
    l,n = map(sp.sympify,core)
    f = sp.sympify(f)
    a,w = 1/(k+m),1/m
    eta=w-a
    h,c=1/(1/(l-k)+a),1/(n-m)+w
    lam=a*a*h*c/(eta*(2*c-eta-h*a*a))
    j=1/(c-eta-h*a*a)
    bf=1/(1/(l-k)+f*a)
    sf=1/(1/(n-m)+f*(w-eta/2))
    ell=2*h*h*a*a*c*(2*c-eta)/((2*c-eta-h*a*a)**2*(c-eta-h*a*a))
    prefactor=sp.factor((1-f)*sf**2*a**2*abs(ell)/(2*abs((1-f)*bf**2*a**2*j)**sp.Rational(3,2)))
    return lam,prefactor


def limiting_ratio(lam,root):
    p=root**2
    mean=sp.Rational(2,3)*(1+lam)*(1-root**3)/(1-p)
    return (mean-(1-p)/2)/sp.sqrt(p*(1-p))


def finite_ratio(lam,heights):
    root=heights[0]
    p=root**2
    total=sum((lo*lo+hi*hi)*(hi-lo) for lo,hi in zip(heights,heights[1:]))
    mean=(1+lam)*total/(1-p)
    return (mean-(1-p)/2)/sp.sqrt(p*(1-p))


def positive_on_arc(expr, variable, end):
    """Check the signs of the Bernstein coefficients, allowing endpoint zeros."""
    expr=sp.factor(expr)
    if expr==0:
        return
    t=sp.Poly(variable,variable)
    signs=[]
    for polynomial in sp.fraction(expr):
        lifted=sp.Poly(polynomial,variable).transform(end*t,1+t)
        signs.append({sp.sign(c) for c in lifted.coeffs()})
    assert signs[0]==signs[1] and len(signs[0])==1


def correction_conditions(matrix, q, correction):
    k,m=map(sp.sympify,matrix)
    a,w=1/(k+m),1/m
    mass=q-sp.S.Half
    first=correction[0,1]/a
    second=(w*mass-correction[1,1])/(w-a)
    return mass, second, mass-second, mass*second-first**2


def check_three_leaf_intervals(matrix,bulk,comp,root,g):
    ordered=matrix[1]==1
    curve=comparison(ordered,bulk)
    sign=1 if ordered else -1
    distance=sp.factor(sign*(bulk-bulk.subs(g,0)))
    b=sp.factor(bulk**2*comp-1)
    constants=("0.34521","0.35312") if ordered else ("0.32479","0.33892")
    endpoints=(((15542899043291,11082273038651),(2054980322261,1462282700101)) if ordered
               else ((1079124238241,756715647161),(17455303304809,12265544606629)))
    for idx,(end,constant) in enumerate(zip((sp.S.Half,sp.Rational(3,4)),constants)):
        bound=sp.Rational(constant)
        p=sp.factor(sign*(b*curve**2-2*bulk*curve-bulk**2+b*bound**2*distance**3))
        linear=sp.factor(2*(b*curve-bulk))
        for test in (*correction_conditions(matrix,*root),sign*bulk.diff(g),linear,
                     curve-1,1-distance,bound**2*linear**2*distance**3-p**2):
            positive_on_arc(test,g,end)
        last=bulk.subs(g,end)
        assert last==sp.Rational(*endpoints[idx])
        print("Uniform arc",matrix,end,last,constant,flush=True)


def comparison(ordered,bulk):
    return (35*bulk-94)/(35*bulk-82) if ordered else 2*(23*bulk-70)/(11*bulk-70)


# g lies between each integer times 10^-8 and its successor. The last
# coordinate is an inward bound on the attainable extremal shear.
SECTIONS={
    True: (("1.401",33453266,"1.36403193"),("1.402",47906058,"1.36443610"),
           ("1.403",59248059,"1.36484624"),("1.404",69000130,"1.36526149")),
    False: (("1.425",64926314,"1.37039486"),("1.426",54831788,"1.36984950"),
            ("1.427",42698566,"1.36929921"),("1.428",25685400,"1.36874298")),
}


def check_six_pairs():
    from fractions import Fraction
    from finite_staircase_sections import at_bulk
    heights=tuple(sp.Rational(24+5*j,54) for j in range(7))
    for ordered,rows in SECTIONS.items():
        matrix=(1,1) if ordered else (1,2)
        core=(2,2) if ordered else (2,1)
        anchors=(((Fraction(7,5),Fraction(15,11)),(Fraction(10,7),Fraction(18,13))) if ordered
                 else ((Fraction(10,7),Fraction(26,19)),(Fraction(7,5),Fraction(11,8))))
        for value,index,inward in rows:
            k,m=map(sp.Rational,(value,inward))
            opposite=at_bulk(2,*anchors,Fraction(value))
            assert opposite>m if ordered else opposite<m
            sides=[]
            for g in (sp.Rational(index,10**8),sp.Rational(index+1,10**8)):
                bulk,comp,root=staircase_arc(matrix,core,sp.S.Half,g,heights)
                assert min(correction_conditions(matrix,*root))>0
                assert (comp>(1/bulk+1/m)**2) if ordered else (comp<(1/bulk+1/m)**2)
                sides.append(sp.sign(bulk-k))
            assert sides==([-1,1] if ordered else [1,-1])
            print("Prescribed bulk",value,"comparison",float(comparison(ordered,k)),"attained side",inward)


def check_finite_staircase_bands():
    """Exact bulk joins between thirteen-leaf grains across positive-distance intervals."""
    from fractions import Fraction
    from math import ceil,floor
    from finite_staircase_sections import at_bulk
    heights=tuple(sp.Rational(24+5*j,54) for j in range(7))
    k=sp.Symbol("K",positive=True)
    for ordered,start,stop,constant in ((True,"1.400567","1.404675",".3008"),
                                        (False,"1.423865","1.428030",".2888")):
        m=1 if ordered else 2
        sig=1 if ordered else -1
        k0=sp.Rational(7,5) if ordered else sp.Rational(10,7)
        matrix_points=(((Fraction(7,5),Fraction(15,11)),(Fraction(10,7),Fraction(18,13))) if ordered
                       else ((Fraction(7,5),Fraction(11,8)),(Fraction(10,7),Fraction(26,19))))
        nodes=[]
        for i in range(20,61):
            bulk,comp,root=staircase_arc((1,m),(2,3-m),sp.S.Half,sp.Rational(i,80),heights)
            assert min(correction_conditions((1,m),*root))>0
            ref=1/(float(comp)**.5-1/float(bulk))
            inward=sp.Rational(ceil(10**10*ref)+1 if ordered else floor(10**10*ref)-1,10**10)
            assert sig*(comp-(1/bulk+1/inward)**2)>0
            target=sp.Rational(floor(10**12*bulk),10**12)
            opposite=at_bulk(2,*matrix_points,Fraction(target))
            assert matrix_points[0][0]<target<=bulk and sig*(inward-matrix_points[0][1])>0
            assert sig*(opposite-inward)>0
            nodes.append((target,inward))
        nodes.sort()
        assert nodes[0][0]<=sp.Rational(start)<sp.Rational(stop)<=nodes[-1][0]
        curve=comparison(ordered,k)
        bound=sp.Rational(constant)**2*(sig*(k-k0))**3
        for left,right in zip(nodes,nodes[1:]):
            join=at_bulk(2,left,right,k)
            polynomial=sp.factor(bound-(join-curve)**2)
            # Transform K=(left+right*t)/(1+t) by homogeneous polynomial arithmetic.
            variable=sp.Poly(k,k)
            numerator,denominator=sp.fraction(polynomial)
            assert numerator.subs(k,left[0])*denominator.subs(k,left[0])>0
            for part in (numerator,denominator):
                poly=sp.Poly(part,k).transform(left[0]+right[0]*variable,1+variable)
                assert len({sp.sign(a) for a in poly.coeffs()})==1
        print("Continuous thirteen-leaf interval",start,stop,constant,flush=True)


def check_staircase_formula():
    lam,z=sp.symbols("lambda z",positive=True)
    optimum=4*(1+lam)*z**4+(1+4*lam)*z**3+(9+12*lam)*z**2-(1+4*lam)*(z+1)
    ratio=limiting_ratio(lam,z)
    assert sp.factor(sp.diff(ratio,z)*6*z**2*(1-z**2)**sp.Rational(3,2)*(1+z)-optimum)==0
    fixed=sp.factor(ratio.subs(z,sp.Rational(4,9)))
    assert fixed==sp.sqrt(65)*(1596*lam+751)/6760
    positive_on_arc((1+lam)*(2+lam)-fixed**2,lam,sp.Rational(3,5))
    three_leaf=(7-2*lam-2*lam**2)**2/(3-2*lam)**3
    positive_on_arc(three_leaf-fixed**2,lam,sp.Rational(12,25))
    k,m,l,n=sp.symbols("k m l n",positive=True)
    a,w=1/(k+m),1/m
    h,c=1/(1/(l-k)+a),1/(n-m)+w
    assert sp.factor(a*a*h*c/((w-a)*(2*c-w+a-h*a*a))-
                     m*n*(l-k)/(k*(l*(m+n)+2*m*n)))==0
    lo,hi=sp.symbols("lo hi")
    assert sp.expand((hi*hi+lo*lo)*(hi-lo)-2*(hi**3-lo**3)/3-(hi-lo)**3/3)==0


def check_multilevel_expansion():
    """Expand the exact harmonic means through degree three without defect formulas."""
    def inverse(series):
        first=series[0].inv() if isinstance(series[0],sp.MatrixBase) else 1/series[0]
        out=[first]
        for j in range(1,4):
            total=sum((series[i]*out[j-i] for i in range(1,j+1)),0*series[0])
            out.append(-first*total)
        return out

    for matrix,core,f,heights in (
            ((1,1),(2,2),sp.S.Half,(sp.Rational(4,9),sp.Rational(2,3),1)),
            ((1,2),(sp.Rational(5,2),sp.Rational(7,5)),sp.Rational(2,5),
             (sp.Rational(1,3),sp.Rational(4,9),sp.Rational(3,4),1)),
            ((2,3),(4,6),sp.Rational(1,6),(sp.Rational(2,5),sp.Rational(7,10),1))):
        k,m,l,n=map(sp.sympify,(*matrix,*core))
        heights=tuple(map(sp.sympify,heights))
        lam,prefactor=contact_constants(matrix,core,f)
        a,w=1/(k+m),1/m
        eta=w-a
        zero=sp.zeros(3)
        di=sp.diag(1/(l-k),1/(n-m),1/(n-m))
        def green(u,v):
            return sp.Matrix([[a,a*u,0],[a*u,w-eta*v,0],[0,0,w-eta*(1-v)]])
        def leaf(amount,u,v):
            coating=[zero,amount*green(u,v),zero,zero]
            return [amount**i for i in range(4)],[di,*coating[1:]],coating
        def join(left,right,weight,sign):
            wave=green(sign,1)
            mean=lambda x,y: [weight*a+(1-weight)*b for a,b in zip(x,y)]
            iq=mean(left[0],right[0])
            q=inverse(iq)
            added=[]
            for inv_core,z,_ in (left,right):
                added.append(inverse([s+c*wave for s,c in zip(z,inverse(inv_core))]))
            z=[s-c*wave for s,c in zip(inverse(mean(*added)),q)]
            masses=mean(inverse(left[0]),inverse(right[0]))
            mu=[v+(c-b)*wave for v,c,b in zip(mean(left[2],right[2]),masses,q)]
            return iq,z,mu
        cur=leaf(lam,0,0)
        for lo,hi in reversed(list(zip(heights,heights[1:]))):
            cur=join(cur,leaf((1+lam)*hi/2,1,1),lo/hi,-1)
            cur=join(cur,leaf((1+lam)*lo/2,-1,1),lo/hi,1)
        _,z,mu=cur
        root=[s-c for s,c in zip(z,mu)]
        root[0]+=f*green(0,sp.S.Half)
        response=[(1-f)*s for s in inverse(root)]
        assert response[1]==zero
        bulk=[s[0,0] for s in response]
        shear=[(s[1,1]+s[2,2])/2 for s in response]
        h=1/(1/(l-k)+a)
        j=1/(1/(n-m)+w-eta-h*a*a)
        bf=1/(1/(l-k)+f*a)
        prob=heights[0]**2
        assert bulk[2]==(1-f)*bf**2*a**2*j*prob*(1-prob)
        gap=shear[3]-bulk[3]*shear[2]/bulk[2]
        ratio=abs(gap)/abs(bulk[2])**sp.Rational(3,2)
        assert sp.simplify(ratio-prefactor*finite_ratio(lam,heights))==0
    print("Independent cubic expansion of multi-level unequal-fraction coatings verified.",flush=True)


def check_arc():
    g=sp.Symbol("g",real=True)
    half=sp.S.Half
    for matrix,core in [((1,1),(2,2)),((1,2),(2,1))]:
        lam,A=contact_constants(matrix,core,half)
        assert lam == sp.Rational(1,5)
        heights=(half,sp.S.One)
        bulk,comp,root=staircase_arc(matrix,core,half,g,heights)
        curve=comparison(matrix[1]==1,bulk)
        k0=bulk.subs(g,0)
        m0=curve.subs(g,0)
        d0=sp.cancel((bulk-k0)/g**2).subs(g,0)
        gap=sp.cancel((comp-(1/bulk+1/curve)**2)/g**3).subs(g,0)/(2*(1/k0+1/m0)/m0**2)
        assert sp.simplify(abs(gap)/abs(d0)**sp.Rational(3,2)-A*finite_ratio(lam,heights))==0
        print("Three-leaf finite coefficient",matrix,core,sp.factor(A*finite_ratio(lam,heights)),flush=True)
        print("Staircase limit at root 4/9",float(A*limiting_ratio(lam,sp.Rational(4,9))),flush=True)
        check_three_leaf_intervals(matrix,bulk,comp,root,g)


if __name__=="__main__":
    check_staircase_formula()
    check_multilevel_expansion()
    check_arc()
    check_six_pairs()
    check_finite_staircase_bands()
