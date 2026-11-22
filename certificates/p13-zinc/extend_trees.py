"""Seed deeper binary laminates from certified trees in bottom-up node order."""

import json

import numpy as np


def normalise(v):
    return v / np.linalg.norm(v, axis=-1, keepdims=True)


def rotation(rng, angle):
    n = normalise(rng.normal(size=3))
    x, y, z = n
    cross = np.array([[0,-z,y],[z,0,-x],[-y,x,0]])
    return np.eye(3) + np.sin(angle)*cross + (1-np.cos(angle))*(cross@cross)


def split_grains(parent, leaves, rng, spread):
    axes = normalise(np.array(parent["axes"]))
    m = len(axes)
    axes = np.repeat(axes, leaves//m, axis=0) + spread*rng.normal(size=(leaves,3))
    extra = leaves-m
    normals = np.vstack((rng.normal(size=(extra,3)), parent["normals"], parent["root_normal"]))
    fractions = np.r_[rng.uniform(.3,.7,extra), np.array(parent["fractions"])/parent["denominator"]]
    return axes, normals, fractions


def stack_copies(parents, rng, spread):
    m = len(parents[0]["axes"])
    rotations = [np.eye(3)] + [rotation(rng,rng.uniform(-spread,spread)) for p in parents[1:]]
    axes = np.vstack([normalise(np.array(p["axes"]))@r.T for p,r in zip(parents,rotations)])
    normals, fractions = [], []
    offset = 0
    count = m//2
    while count:
        part = slice(offset,offset+count)
        for p,r in zip(parents,rotations):
            normals.extend(normalise(np.array(p["normals"][part]))@r.T)
            fractions.extend(np.array(p["fractions"][part])/p["denominator"])
        offset += count
        count //= 2
    extra = len(parents)-1
    normals.extend(rng.normal(size=(extra,3)))
    normals.append(parents[0]["root_normal"])
    fractions.extend(rng.uniform(.25,.75,extra))
    return axes, np.array(normals), np.array(fractions)


def initialise(path, targets, restarts, leaves, seed):
    bank = json.loads(path.read_text())["trees"]
    sizes = {len(t["axes"]) for t in bank}
    if len(sizes)!=1:
        raise ValueError("warm-start trees must have the same number of leaves")
    m = sizes.pop()
    if m < 2 or m & (m-1) or leaves < 2*m:
        raise ValueError("use a depth of at least one level beyond the input trees")
    rng = np.random.default_rng(seed)
    out = []
    for target in targets:
        for side in ("low","high"):
            candidates = sorted((p for p in bank if p["side"]==side),
                                key=lambda p:abs(p["target"]-target))
            if not candidates:
                raise ValueError(f"missing {side}-shear warm start")
            for j in range(restarts):
                parent = candidates[(j//4) % min(3,len(candidates))]
                if j%2 == 0:
                    args = split_grains(parent, leaves, rng, (.18,.65)[(j//2)%2])
                else:
                    siblings = [parent] * (leaves//m)
                    if j%4==3:
                        siblings[1:] = [candidates[rng.integers(min(4,len(candidates)))]
                                        for _ in siblings[1:]]
                    args = stack_copies(siblings, rng, (.45,2.8)[(j//2)%2])
                axes, normals, fractions = args
                f = np.clip(fractions,1e-5,1-1e-5)
                out.append((normalise(axes),normalise(normals),np.log(f/(1-f))))
    return [np.stack(values).astype(np.float32) for values in zip(*out)]
