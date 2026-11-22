"""Small arithmetic checks for the laminate, its motion, and its stress tensor."""

from math import cos, pi, sin, sqrt

import numpy as np


I = np.eye(2)
J = np.array([[0.0, -1.0], [1.0, 0.0]])
reflect = np.diag([1.0, -1.0])
basis = np.array([np.diag([1, 0]), np.diag([0, 1]), np.fliplr(I) / sqrt(2)])
dev_basis = np.array([[1 / sqrt(2), -1 / sqrt(2), 0], [0, 0, 1]]).T


def require_close(actual, expected):
    np.testing.assert_allclose(actual, expected, rtol=2e-9, atol=3e-11)


def layer_tensor(hard, core, fraction, tangent_angle):
    """Minimize the two-strain energy over the compatible jump (Kelvin basis)."""
    normal = np.array([-sin(tangent_angle), cos(tangent_angle)])
    jump = np.array([matrix @ normal for matrix in basis])
    contrast = hard - core
    traction = jump.T @ contrast
    hessian = jump.T @ ((1 - fraction) * hard + fraction * core) @ jump
    return (
        fraction * hard
        + (1 - fraction) * core
        - fraction * (1 - fraction) * traction.T @ np.linalg.solve(hessian, traction)
    )


def check_tensor(f, fractions, bulk):
    hard = np.array([[bulk + 1, bulk - 1, 0], [bulk - 1, bulk + 1, 0], [0, 0, 2]])
    cores = []
    for sign in (1, -1):
        core = np.zeros((3, 3))
        for p, angle in zip(fractions[:2], (-sign * pi / 3, sign * pi / 3)):
            core = layer_tensor(hard, core, p, angle)
        cores.append(core)
    require_close(cores[0], cores[1])
    root = layer_tensor(hard, cores[0], fractions[2], 0)
    shear = f * bulk / ((2 - f) * bulk + 2 * (1 - f))
    require_close(root @ dev_basis, 2 * shear * dev_basis)
    dilation = np.array([1, 1, 0])
    effective_bulk = f * bulk / ((1 - f) * bulk + 1)
    require_close(root @ dilation, 2 * effective_bulk * dilation)


def check_path(lam, fractions):
    p1, p2, p3 = fractions
    v = np.array([0.5, sqrt(3) / 2])
    w = reflect @ v
    for t in np.linspace(lam, 1, 49):
        c = (t * t - p3) / (1 - p3)
        a = (sqrt(1 - (v[1] * c) ** 2) - v[0]) / v[1]
        B = np.array([[1, a], [0, c]])
        core = (B + reflect @ B @ reflect) / 2
        require_close(p3 * I + (1 - p3) * core, np.diag([1, t * t]))
        rotated_v = B @ v
        R = np.column_stack([rotated_v, J @ rotated_v]) @ np.column_stack([v, J @ v]).T
        require_close(R.T @ R, I)
        H = (B - p2 * R) / (1 - p2)
        require_close(H @ v, rotated_v)
        h, k = H @ w, H @ J @ w
        assert h @ h <= 1 + 3e-13
        det = np.linalg.det(H)
        assert det > p1
        discriminant = max(0.0, (h @ k) ** 2 + (k @ k) * (1 - h @ h))
        roots = (-h @ k + np.array([-1, 1]) * sqrt(discriminant)) / (k @ k)
        assert roots[0] <= 1e-7 and roots[1] >= -1e-7
        for slope in roots:
            tangent = h + slope * k
            require_close(tangent @ tangent, 1.0)
            normal_in_void = (k - p1 * J @ tangent) / (1 - p1)
            require_close(np.linalg.det(np.column_stack([tangent, normal_in_void])),
                          (det - p1) / (1 - p1))
        D = np.diag([1, t * t])
        Q = (I + J) / sqrt(2)
        for _ in range(20):
            tilted = Q @ D @ Q.T
            unit_tangent = tilted[:, 0] / np.linalg.norm(tilted[:, 0])
            aligned = np.column_stack([unit_tangent, J @ unit_tangent]).T @ tilted
            D = (aligned + reflect @ aligned @ reflect) / 2
        require_close(D, t * I)


def check_shells():
    for determinant, fraction in ((0.3175, 0.3), (0.9999995, 0.999), (0.03, 0.001)):
        A = np.array([[1, 0.4], [0.17, determinant + 0.068]])
        r0 = sqrt(1 - fraction)

        def shell_map(z):
            r = max(abs(z))
            g = sqrt(1 + (r * r - 1) / determinant)
            return (g / r) * (A @ z)

        for direction in (np.array([1, 0.31]), np.array([-0.2, -1])):
            require_close(shell_map(direction), A @ direction)
            for relative_radius in (0.1, 0.5, 0.9):
                z = (r0 + (1 - r0) * relative_radius) * direction
                step = 1e-7
                gradient = np.column_stack([
                    (shell_map(z + step * e) - shell_map(z - step * e)) / (2 * step)
                    for e in I
                ])
                np.testing.assert_allclose(np.linalg.det(gradient), 1, atol=2e-7)


if __name__ == "__main__":
    for lam in (0.03, 0.2, 0.5, 0.75, 0.95, 0.999):
        f = lam**2 * (1 - 1e-5)
        fractions = [f / (3 - j * f) for j in range(3)]
        for bulk in (0.3, 2, 100):
            check_tensor(f, fractions, bulk)
        check_path(lam, fractions)
        print(f"lambda={lam:.3f}  target={lam**2 / (2 - lam**2):.9f}  checks passed")
    check_shells()
    print("Square shell determinants and boundary traces checked")
