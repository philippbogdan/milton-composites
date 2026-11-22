"""Energy budget of the path for three members of the sequence (sampled).

Uses the complete multi-level map of check_full_chain.py (50-digit arithmetic)
and adds the last step of the construction, the shell repair, cell by cell:
  plates        : solid, gradient L_1 * rotation;
  sheet cells   : solid with a tiny hole; energy density (|F|^2-2)/2 of the
                  sampled gradient (normalised to determinant one);
  void cells    : thin square shell of area fraction A_SOFT around a hole;
  joint cells   : square shell of area fraction A_EXC = half the smallest void
                  determinant of the whole stroke.
For a shell cell with entering gradient A the cell-averaged energy of the
radial shell map is computed by quadrature.  The energy per unit reference
area is then  E(t)/mu = sum over kinds of (area fraction) x (mean cell energy).

Members: collar fraction COL and turn fraction OM shrink together; the
wavelength ratio NW grows so that (wavelength)/(collar) stays 1/40.
The piecewise affine interpolation is not carried out (its error is tested
separately); one pairing level only, so the cost of L_1 is a floor.

One task:   python3 check_energy_budget.py TASK      (TASK = 0..17, writes logs/budget_TASK.json)
All tasks:  xpu -n 18 python3 check_energy_budget.py '$XPU_TASK'
Table:      python3 check_energy_budget.py table
"""
import sys, json, os, random
sys.dont_write_bytecode = True
import numpy as np
from mpmath import mp, mpf
import check_full_chain as fc

MEMBERS = [dict(name="A", COL=10, OM=20), dict(name="B", COL=40, OM=80), dict(name="C", COL=160, OM=320)]
CASES = [("0.85", "0.95"), ("0.6", "0.8")]
TFRAC = [0.5, 0.75, 1.0]            # t = 1 - TFRAC * (1 - lambda)
NSAMP = 14000
A_SOFT_REL = 0.02                   # void-cell shell fraction, relative to the smallest void determinant

def shell_energy(G, alpha, n=60):
    """cell-averaged (|F|^2-2)/2 of the radial shell map with entering gradients G (m,2,2), square cell [-1,1]^2"""
    c = (np.arange(n) + 0.5) / n * 2 - 1
    Z1, Z2 = np.meshgrid(c, c, indexing='ij'); z = np.stack([Z1.ravel(), Z2.ravel()], 1)
    r = np.abs(z).max(1); r0 = np.sqrt(1 - alpha)
    keep = r >= r0; z = z[keep]; r = r[keep]
    gradr = np.where((np.abs(z[:, 0]) >= np.abs(z[:, 1]))[:, None], np.stack([np.sign(z[:, 0]), 0 * r], 1), np.stack([0 * r, np.sign(z[:, 1])], 1))
    D = G[:, 0, 0] * G[:, 1, 1] - G[:, 0, 1] * G[:, 1, 0]
    out = np.zeros(len(G))
    for i in range(len(G)):
        g = np.sqrt(1 + (r * r - 1) / D[i]); gp = r / (D[i] * g)
        M = (g / r)[:, None, None] * np.eye(2)[None] + ((gp / r - g / r ** 2))[:, None, None] * z[:, :, None] * gradr[:, None, :]
        F = np.einsum('ij,njk->nik', G[i], M)
        out[i] = 0.5 * ((F ** 2).sum((1, 2)) - 2).sum() / (n * n)       # average over the whole cell (zero in the hole)
    return out

def task(k):
    mi, rest = divmod(k, len(CASES) * len(TFRAC)); ci, ti = divmod(rest, len(TFRAC))
    mem = MEMBERS[mi]; f, lam = CASES[ci]
    fc.COL = mpf(1) / mem["COL"]; fc.OM = mpf(1) / mem["OM"]; fc.NW = 40 * mem["COL"]
    random.seed(1000 + k)
    t = 1 - TFRAC[ti] * (1 - float(lam))
    fm, tm = mpf(f), mpf(repr(t))
    ymap, K, Lfin = fc.build(fm, tm)
    eps = mpf(10) ** -30
    labs, Gs = [], []
    for _ in range(NSAMP):
        x = (mpf(random.random()), mpf(random.random()))
        y0, key = ymap(x); cols = []; ok = True
        for j in range(2):
            e = (eps, mpf(0)) if j == 0 else (mpf(0), eps)
            yp, kp = ymap((x[0] + e[0], x[1] + e[1])); ym, km = ymap((x[0] - e[0], x[1] - e[1]))
            if kp != key or km != key: ok = False; break
            cols.append((float((yp[0] - ym[0]) / (2 * eps)), float((yp[1] - ym[1]) / (2 * eps))))
        if not ok: continue
        labs.append(key[0]); Gs.append([[cols[0][0], cols[1][0]], [cols[0][1], cols[1][1]]])
    G = np.array(Gs); labs = np.array(labs); n = len(labs)
    det = G[:, 0, 0] * G[:, 1, 1] - G[:, 0, 1] * G[:, 1, 0]
    assert det.min() > 0
    ff, ll = float(f), float(lam)
    vmin = (ll * ll - ff) / (1 - ff)                    # smallest void determinant of the stroke
    a_exc = 0.5 * vmin; a_soft = A_SOFT_REL * vmin
    res = dict(member=mem["name"], f=ff, lam=ll, t=t, n=n, mindet=float(det.min()), a_exc=a_exc, a_soft=a_soft, parts={}, areas={})
    total = 0.0
    for lab in ['plate3', 'plate2', 'sheet', 'void', 'exc1', 'exc2', 'exch', 'exc3', 'excP']:
        m = labs == lab
        if not m.any(): continue
        if lab in ('plate3', 'plate2'):
            e = 0.5 * ((G[m] ** 2).sum((1, 2)) - 2)
        elif lab == 'sheet':
            Gn = G[m] / np.sqrt(det[m])[:, None, None]; e = 0.5 * ((Gn ** 2).sum((1, 2)) - 2)
        elif lab == 'void':
            e = shell_energy(G[m], a_soft)
        else:
            e = shell_energy(G[m], a_exc)
        contrib = m.mean() * e.mean()
        res['parts'][lab] = contrib; res['areas'][lab] = float(m.mean()); total += contrib
    res['total'] = total
    os.makedirs('logs', exist_ok=True)
    json.dump(res, open('logs/budget_%d.json' % k, 'w'))
    print("task %d: member %s f=%.2f t=%.4f: E/mu = %.4f" % (k, mem["name"], ff, t, total))

def table():
    rows = [json.load(open('logs/budget_%d.json' % k)) for k in range(len(MEMBERS) * len(CASES) * len(TFRAC))]
    print("Energy per unit reference area, E(t)/mu, of the complete instance with shell repair (sampled, %d points per entry)" % NSAMP)
    print("member: collar fraction 1/COL of each parent, turn fraction OM, wavelength = collar/40")
    for ci, (f, lam) in enumerate(CASES):
        print("\nf = %s, lambda = %s  (joint shells %.3f, void shells %.4f of their cells)" % (f, lam, rows[ci * len(TFRAC)]['a_exc'], rows[ci * len(TFRAC)]['a_soft']))
        print(" member  COL    OM     t       E/mu     = plates   sheets(turns)  void shells  joints   | joint area  min det")
        for mi, mem in enumerate(MEMBERS):
            best = 0.0
            for ti in range(len(TFRAC)):
                r = rows[(mi * len(CASES) + ci) * len(TFRAC) + ti]
                p = r['parts']; j = sum(v for k2, v in p.items() if k2.startswith('exc')); ja = sum(v for k2, v in r['areas'].items() if k2.startswith('exc'))
                print("   %s    1/%-4d 1/%-4d %.4f  %.5f    %.5f  %.5f        %.5f      %.5f  |  %.3f      %.4f" % (
                    r['member'], mem['COL'], mem['OM'], r['t'], r['total'], p.get('plate3', 0) + p.get('plate2', 0), p.get('sheet', 0), p.get('void', 0), j, ja, r['mindet']))
                best = max(best, r['total'])
            print("   %s    max over the sampled t: %.5f" % (mem['name'], best))

if __name__ == "__main__":
    if sys.argv[1] == "table": table()
    else: task(int(sys.argv[1]))
