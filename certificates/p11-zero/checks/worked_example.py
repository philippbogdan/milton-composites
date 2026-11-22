"""Numbers for a worked example: stroke lambda = 0.95 (5% shortening), several f < lambda^2."""
import numpy as np
q = np.sqrt(3) / 2
v = np.array([0.5, q]); w = np.array([0.5, -q]); n = np.array([q, 0.5])
lam = 0.95
print("lambda = %.2f: lambda^2 = %.4f, bound lambda^2/(2-lambda^2) = %.6f" % (lam, lam ** 2, lam ** 2 / (2 - lam ** 2)))
print("  f      f/(2-f)   p3      p2      p1     | at t=lambda: c      plate angle  fold angles of sheets (deg)   sheet fraction at +   void det  pairing ratio r0-1 -> r1-1 -> r2-1")
for f in [0.80, 0.88, 0.90]:
    p1, p2, p3 = f / 3, f / (3 - f), f / (3 - 2 * f)
    t = lam
    c = (t * t - p3) / (1 - p3); u = np.sqrt(1 - q * q * c * c); a = (u - 0.5) / q
    B = np.array([[1, a], [0, c]]); Bv = B @ v
    cs, sn = Bv @ v, Bv[1] * v[0] - Bv[0] * v[1]
    R = np.array([[cs, -sn], [sn, cs]]); H = (B - p2 * R) / (1 - p2)
    h, k = H @ w, H @ n
    A2, B2, C2 = k @ k, 2 * h @ k, h @ h - 1
    disc = B2 * B2 - 4 * A2 * C2
    gp, gm = (-B2 + np.sqrt(disc)) / (2 * A2), (-B2 - np.sqrt(disc)) / (2 * A2)
    pp, pm = h + gp * k, h + gm * k
    ang = lambda z: np.degrees(np.arctan2(z[1], z[0]))
    frac_plus = -gm / (gp - gm)
    r = t ** -2; rs = [r - 1]
    for _ in range(2):
        r = 0.5 * (r + 1 / r); rs.append(r - 1)
    print("  %.2f   %.4f    %.4f  %.4f  %.4f |              %.4f  %.2f        %+.2f, %+.2f (ref %.0f)          %.3f                 %.4f    %.1e -> %.1e -> %.1e" % (
        f, f / (2 - f), p3, p2, p1, c, ang(Bv), ang(pp), ang(pm), ang(w), frac_plus, (t * t - f) / (1 - f), rs[0], rs[1], rs[2]))
