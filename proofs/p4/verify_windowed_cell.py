"""Two rigorous reciprocal-contrast readings on an ordinary half-volume windowed cell."""

from fractions import Fraction as Q

import numpy as np

from verify_voxel import bounds


def mask(width):
    # A complete unit-phase wall in y and z, and a partial one in x.
    # The x wall covers widths 2,3,4 and heights 6,4,3 respectively.
    i,j,k=np.indices((12,12,12))
    result=(j>=3)&(k>=3)&~((i<width)&(k<3+12//width))
    assert 2*int(result.sum())==result.size
    return result


def trace_interval(cell,z):
    boxes=[bounds(cell.transpose(order),z) for order in [(0,1,2),(1,2,0),(2,0,1)]]
    return tuple(sum(values)/3 for values in zip(*boxes))


def outward(value,upper):
    scale=10**8
    n,d=value.numerator*scale,value.denominator
    return -((-n)//d)/scale if upper else (n//d)/scale


if __name__=="__main__":
    cutoff=Q(4321,16250)-Q(18,10**7)
    for width in (2,3,4):
        cell=mask(width)
        hz=tuple(x/25 for x in trace_interval(cell,Q(25)))
        lz=trace_interval(cell,Q(1,25))
        score=tuple((841*h+10201*l)/16900 for h,l in zip(hz,lz))
        def show(box):
            return f"[{outward(box[0],False):.8f}, {outward(box[1],True):.8f}]"
        print(f"Width {width}/12, H25 {show(hz)}, L25 {show(lz)}, score {show(score)}",flush=True)
        if score[0]>=cutoff:
            print("Certified crossing.",flush=True)
        elif score[1]<cutoff:
            print("Upper bound below cutoff.",flush=True)
        else:
            print("Enclosure overlaps cutoff.",flush=True)
