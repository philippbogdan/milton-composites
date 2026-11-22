"""Verify every share and the trace as an identity in Q(h), using only the physical layer rules."""
from pathlib import Path
import json
from flint import fmpq as Q, fmpq_poly as P

ROOT = Path(__file__).resolve().parent
ONE = (P([1]), P([1]))
PHASE1 = (P([1, 1]), P([1]))
ZERO = (P([]), P([1]))
counts = {"splits": 0, "leaves": 0, "depth": 0, "highest_polynomial_degree": 0}


def reduce_pair(numerator, denominator):
    assert denominator
    common = numerator.gcd(denominator)
    n, nr = divmod(numerator, common)
    d, dr = divmod(denominator, common)
    assert not nr and not dr and d[0] != 0
    n, d = n / d[0], d / d[0]
    counts["highest_polynomial_degree"] = max(counts["highest_polynomial_degree"], n.degree(), d.degree())
    return n, d


def add(x, y):
    return reduce_pair(x[0]*y[1] + y[0]*x[1], x[1]*y[1])


def scale(q, x):
    return q*x[0], x[1]


def inverse(x):
    assert x[0]
    return x[1], x[0]


def evaluate(node, depth=0):
    counts["depth"] = max(depth,counts["depth"])
    if isinstance(node,str):
        counts["leaves"] += 1
        assert node in ("P1","P2")
        return (Q(1),[PHASE1]*3) if node=="P1" else (Q(0),[ONE]*3)
    counts["splits"] += 1
    n=("x","y","z").index(node["n"])
    children=[(Q(share),evaluate(child,depth+1)) for share,child in node["plies"]]
    assert all(0<q<1 for q,_ in children) and sum(q for q,_ in children)==1
    f=sum(q*k[0] for q,k in children)
    axes=[]
    for axis in range(3):
        y=ZERO
        for q,(_,child) in children:
            reading=child[axis]
            y=add(y,scale(q,inverse(reading) if axis==n else reading))
        axes.append(inverse(y) if axis==n else y)
    return f,axes


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    f,k=evaluate(json.loads((ROOT/"tree_72_30_24.json").read_bytes()))
    result=scale(Q(1,3),add(add(k[0],k[1]),k[2]))
    u=Q(1,3)
    assert f==Q(5,12)
    goal=(P([1,f+u,f*u-f*(1-f)/3]),P([1,u]))
    assert result[0]*goal[1] == goal[0]*result[1]
    print(json.dumps(dict(fraction=str(f),pole=str(u),trace_over_three="("+str(result[0])+") / ("+str(result[1])+")",**counts),indent=2))
