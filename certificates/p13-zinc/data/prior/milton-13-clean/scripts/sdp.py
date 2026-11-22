"""Small dense log-barrier solver for   max c.y  s.t.  F_k(y)=F_k0+sum_j y_j F_kj >= 0 (PSD),
optionally with linear inequalities  lin0 + Lin y >= 0.  numpy only."""
import numpy as np

class LMI:
    def __init__(self, F0, Fs):
        self.F0 = np.asarray(F0, float)
        self.Fs = np.asarray(Fs, float)          # (p, n, n)
    def val(self, y):
        return self.F0 + np.tensordot(y, self.Fs, axes=1)

def _chol(F):
    try:
        return np.linalg.cholesky(F)
    except np.linalg.LinAlgError:
        return None

def barrier_terms(blocks, lin0, Lin, y):
    p = len(y)
    g = np.zeros(p); H = np.zeros((p, p)); val = 0.0
    for b in blocks:
        F = b.val(y); F = 0.5 * (F + F.T)
        L = _chol(F)
        if L is None:
            return None
        val -= 2.0 * np.sum(np.log(np.diag(L)))
        Li = np.linalg.inv(L)
        S = np.einsum('ab,pbc,dc->pad', Li, b.Fs, Li, optimize=True)
        g -= np.einsum('paa->p', S)
        Sf = S.reshape(p, -1)
        H += Sf @ Sf.T
    if Lin is not None:
        s = lin0 + Lin @ y
        if np.any(s <= 0):
            return None
        val -= np.sum(np.log(s))
        g -= Lin.T @ (1.0 / s)
        H += (Lin.T * (1.0 / s ** 2)) @ Lin
    return val, g, H

def feasible(blocks, lin0, Lin, y):
    for b in blocks:
        F = b.val(y)
        if _chol(0.5 * (F + F.T)) is None:
            return False
    if Lin is not None and np.any(lin0 + Lin @ y <= 0):
        return False
    return True

def solve(c, blocks, y0, lin0=None, Lin=None, t0=1.0, mu=4.0, tmax=1e11, tol=1e-9, verbose=False, maxit=200):
    """Returns (y, value, gap_bound). y0 must be strictly feasible."""
    y = np.array(y0, float); c = np.asarray(c, float)
    assert feasible(blocks, lin0, Lin, y), "start not strictly feasible"
    nu = sum(b.F0.shape[0] for b in blocks) + (0 if Lin is None else len(lin0))
    t = t0
    while True:
        for it in range(maxit):
            bt = barrier_terms(blocks, lin0, Lin, y)
            val, g, H = bt
            g = g - t * c
            f = val - t * (c @ y)
            try:
                dy = -np.linalg.solve(H, g)
            except np.linalg.LinAlgError:
                dy = -np.linalg.lstsq(H, g, rcond=None)[0]
            dec = -(g @ dy)
            if dec < tol:
                break
            step = 1.0
            ok = False
            while step > 1e-14:
                yn = y + step * dy
                bt2 = barrier_terms(blocks, lin0, Lin, yn)
                if bt2 is not None:
                    fn = bt2[0] - t * (c @ yn)
                    if fn <= f - 0.25 * step * dec:
                        ok = True
                        break
                step *= 0.5
            if not ok:
                break
            y = yn
        if verbose:
            print(f"t={t:.2e} obj={c @ y:.12f} gap<={nu / t:.2e} its={it}")
        if t >= tmax:
            break
        t *= mu
    return y, c @ y, nu / t
