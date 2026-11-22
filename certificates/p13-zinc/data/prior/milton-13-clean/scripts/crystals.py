"""Sample single-crystal stiffnesses (Kelvin basis). Real-material constants are representative
handbook values in GPa (Voigt notation C_IJ), converted to the orthonormal Kelvin basis."""
import numpy as np
from elas import cubic

def from_voigt(Cv):
    """Voigt 6x6 (order 11,22,33,23,13,12) -> Kelvin."""
    Cv = np.asarray(Cv, float)
    w = np.array([1, 1, 1, np.sqrt(2), np.sqrt(2), np.sqrt(2)])
    return Cv * np.outer(w, w)

def voigt_sym(entries):
    C = np.zeros((6, 6))
    for (i, j), v in entries.items():
        C[i - 1, j - 1] = v; C[j - 1, i - 1] = v
    return C

def copper():
    c11, c12, c44 = 168.4, 121.4, 75.4
    return from_voigt(voigt_sym({(1, 1): c11, (2, 2): c11, (3, 3): c11, (1, 2): c12, (1, 3): c12, (2, 3): c12,
                                 (4, 4): c44, (5, 5): c44, (6, 6): c44}))

def zinc():
    c11, c12, c13, c33, c44 = 165.0, 31.1, 50.0, 61.8, 39.6
    c66 = (c11 - c12) / 2
    return from_voigt(voigt_sym({(1, 1): c11, (2, 2): c11, (3, 3): c33, (1, 2): c12, (1, 3): c13, (2, 3): c13,
                                 (4, 4): c44, (5, 5): c44, (6, 6): c66}))

def quartz():
    c11, c12, c13, c14, c33, c44 = 86.6, 6.7, 12.6, -17.8, 106.1, 57.8
    c66 = (c11 - c12) / 2
    return from_voigt(voigt_sym({(1, 1): c11, (2, 2): c11, (3, 3): c33, (1, 2): c12, (1, 3): c13, (2, 3): c13,
                                 (4, 4): c44, (5, 5): c44, (6, 6): c66, (1, 4): c14, (2, 4): -c14, (5, 6): c14}))

def olivine():
    return from_voigt(voigt_sym({(1, 1): 320.0, (2, 2): 196.0, (3, 3): 233.0, (1, 2): 68.0, (1, 3): 71.0, (2, 3): 76.0,
                                 (4, 4): 64.0, (5, 5): 77.0, (6, 6): 78.0}))

def example():
    z = np.array([1, 1, 1, 0, 0, 0.]); h = np.array([1, -1, 0, 0, 0, 0.])
    return np.eye(6) + (np.outer(z, h) + np.outer(h, z)) / 3

def benchmark():
    return cubic(1, 1, 0.5)

CRYSTALS = dict(copper=copper, zinc=zinc, quartz=quartz, olivine=olivine, example=example, benchmark=benchmark)
