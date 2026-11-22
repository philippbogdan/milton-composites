"""Evaluate the physical increasing-depth laminates from LOW_H.md."""

from math import sqrt

import numpy as np


def stack(axis, *plies):
    shares = [share for share, _ in plies]
    assert min(shares) >= 0 and abs(sum(shares) - 1) < 1e-13
    fraction = sum(share * f for share, (f, _) in plies)
    tensor = sum(share * k for share, (_, k) in plies)
    tensor[:, axis] = 1 / sum(share / k[:, axis] for share, (_, k) in plies)
    return fraction, tensor


def pair(axis, share, a, b):
    return stack(axis, (share, a), (1-share, b))


def exchange(material, i, j):
    f, tensor = material
    perm = [0, 1, 2]
    perm[i], perm[j] = perm[j], perm[i]
    return f, tensor[:, perm]


def finite_truncation(f, r, n, contrasts):
    h = f+3*r-1
    t = 1-h
    x, y, z = range(3)
    phase_one = 1.0, np.repeat(contrasts[:, None], 3, axis=1)
    phase_two = 0.0, np.ones_like(phase_one[1])

    def simple(axis, fraction):
        return pair(axis, fraction, phase_one, phase_two)

    def inverse(value):
        b = 1+h+2*(t-value)
        c = h*(1+t-value)
        return 2*c / (b+sqrt(b*b-4*c))

    lower = [r]
    k = h
    upper = pair(y, (1-2*h)/t, simple(x, t), phase_two)
    for _ in range(n):
        lower.append(inverse(lower[-1]))
        a = inverse(k)
        w = h-a
        sheet = pair(x, (a-h+k)/(2*k-h), upper, simple(z, 1-k))
        sheet = pair(y, (2*a-h)/(k-h+a), sheet, simple(z, 1-k))
        top = (a-w)/(k-w)
        split = w*(1-w)/(a*(1-a))
        upper = stack(z, (top, sheet), ((1-top)*split, simple(y, 1-a)),
                      ((1-top)*(1-split), simple(x, 1-a)))
        upper = exchange(upper, y, z)
        k = a

    end = lower[-1]
    tail_f = 1+h-3*end
    correction = (tail_f-upper[0])/(1-upper[0])
    physical = pair(x, correction, phase_one, upper)
    coefficient = (1-end)*(h-end)
    q = np.array([coefficient, (tail_f*h-coefficient)/2, (tail_f*h-coefficient)/2])
    s = contrasts[:, None]-1
    formal = tail_f, (1+(tail_f+end)*s+q*s**2)/(1+end*s)

    def propagate(material):
        for j in reversed(range(n)):
            a, k = lower[j], lower[j+1]
            ell, w = h-k, h-a
            high = (a-ell)/(k-ell)
            b = stack(x, (high/2, material), (high/2, exchange(material, y, z)),
                      ((1-high)/2, simple(y, 1-k)), ((1-high)/2, simple(z, 1-k)))
            fine = simple(x, 1-a)
            upper = pair(y, (k-a)/(k-ell), fine, b)
            beta = (k-a)/(k-w)
            root = stack(z, (beta/2, fine), (beta/2, exchange(fine, x, y)),
                         ((1-beta)/2, upper), ((1-beta)/2, exchange(upper, x, y)))
            material = exchange(root, x, z)
        first = pair(z, 1/3, exchange(root, x, z), exchange(root, y, z))
        return pair(x, 1/2, first, exchange(first, y, z))

    exact = 1+f*s-f*(1-f)*s**2/(3*(1+r*s))
    expected_f, expected_tensor = propagate(formal)
    root_f, physical_tensor = propagate(physical)
    assert abs(expected_f-f) < 2e-14 and abs(root_f-f) < 2e-14
    assert np.max(abs(expected_tensor/exact-1)) < 2e-13
    error = np.max(abs(physical_tensor/exact-1), axis=1)
    tail_error = np.max(abs(physical[1]/formal[1]-1), axis=1)
    positive_real = (contrasts.imag == 0) & (contrasts.real > 0)
    assert np.all(error[positive_real] <= tail_error[positive_real]+2e-13)
    return max(error)


if __name__ == "__main__":
    contrasts = np.array([0.1, 2, 10, 1.1+2j])
    for fraction, pole in [(0.25, 0.41), (0.75, 0.2)]:
        errors = [finite_truncation(fraction, pole, depth, contrasts) for depth in (1, 3, 6)]
        print(f"f={fraction}, u={pole}: maximum relative component errors at n=1,3,6 "
              + ", ".join(f"{v:.4g}" for v in errors))
        assert errors[2] < errors[1] < errors[0]
