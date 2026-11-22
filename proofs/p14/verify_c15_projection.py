"""Exact squared singular values for contraction of a harmonic fourth tensor."""
from collections import Counter
from itertools import combinations_with_replacement
from math import factorial, prod
import sympy as sp

def components(order):
    return list(combinations_with_replacement(range(3),order))

def metric(indices):
    return sp.diag(*(factorial(len(a))//prod(factorial(m) for m in Counter(a).values()) for a in indices))

def check():
    two,three,four=map(components,(2,3,4))
    trace=sp.zeros(len(two),len(four))
    for row,pair in enumerate(two):
        for j in range(3):
            trace[row,four.index(tuple(sorted(pair+(j,j))))]+=1
    basis=sp.Matrix.hstack(*trace.nullspace())
    assert basis.shape==(15,9)
    contract=sp.zeros(len(three),len(four))
    for row,triplet in enumerate(three):
        contract[row,four.index(tuple(sorted(triplet+(2,))))]=1
    gram=basis.T*metric(four)*basis
    normal=contract*basis
    values=(gram.inv()*normal.T*metric(three)*normal).eigenvals()
    assert values=={sp.Rational(16-j*j,28):1 if j==0 else 2 for j in range(5)}
    print('Largest squared contraction on the harmonic subspace is exactly 4/7.')
if __name__=='__main__':
    if not __debug__:raise SystemExit('Run with assertions enabled.')
    check()
