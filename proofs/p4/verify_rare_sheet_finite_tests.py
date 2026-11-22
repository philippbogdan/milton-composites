"""Exact arithmetic for the two finite-reading tests and their reference grains."""

import sympy as sp


Q = sp.Rational
I = sp.eye(3)
x, y, z = [I[:, i] for i in range(3)]
m, k = Q(1, 6), Q(5, 6)
B = sp.diag(0, m, k)


def projector(v):
    return v*v.T/v.dot(v)


def laminate(A, D, share, n):
    d = (A-D)*n
    return share*A+(1-share)*D-share*(1-share)*d*d.T/n.dot(((1-share)*A+share*D)*n)


def shorted(A, n):
    v = A*n
    return A-v*v.T/n.dot(v)


def check_readings(F, n, plus, minus, nominal, contrast, loss):
    C = B-F*projector(n)
    assert plus.trace() == minus.trace() == 1-F
    assert all(W.is_positive_semidefinite for W in (plus, minus))

    def conductivity(value):
        t = value-1
        coated = [I+F*t*(I+t*W).inv() for W in (plus, minus)]
        return laminate(*coated, Q(1, 2), n)

    h = Q(1, 10**4)
    Aplus = (conductivity(1+h)-I)/h
    Aminus = (I-conductivity(1-h))/h
    D0 = (Aplus+Aminus)/2
    D1 = (Aminus-Aplus)/(2*h)
    Mh = (C*C*D0-2*C*D1+(D0-F*I)/h**2).trace()
    M = F*sum(((C-W)**2).trace() for W in (plus, minus))/2
    assert 0 < M <= Mh <= M/(1-h**2)
    assert Mh < (1+Q(1, 2*10**6))*nominal
    observed_N = (B*shorted(conductivity(contrast)/contrast, n)*B).trace()
    assert observed_N < nominal/10**6

    eta = Q(9, 4*contrast)
    retained = F/(F+(1-F)*eta)
    upper = (1+Q(1, 2*10**6))*nominal
    lower = (1-(loss-Q(1, 10))/10**6)*nominal
    assert retained*(upper+16*eta) < (1+Q(1, 10**6))*nominal
    assert retained*lower > (1-Q(loss, 10**6))*nominal

    matrix_bound = (C*C).trace()+F*(1-F)
    energy_upper = upper+matrix_bound/contrast
    defect_upper = energy_upper-lower
    hall_lower = (2*m*k*F*n[0]/energy_upper
                  * (1-(5*defect_upper+2*matrix_bound/contrast)/lower))
    clearance_upper = (m**2+k**2)/(contrast*lower-(m**2+k**2))
    if loss == 1:
        assert hall_lower > 27*10**18 and clearance_upper < Q(73, 10**12)
        matrix_fraction = Q(142, 10**8)
        plateau = Q(87, 100)
    else:
        assert hall_lower > 22*10**5 and clearance_upper < Q(58, 10**12)
        matrix_fraction = Q(243, 10**8)
        plateau = Q(80, 100)
        spectral_cut = Q(1, 10**28)
        assert 1-matrix_fraction*(1+1/((contrast-1)*spectral_cut)) > Q(975, 1000)
    scaled_defect = defect_upper/lower
    leakage = matrix_bound/(contrast*lower)
    residual = matrix_fraction-scaled_defect-leakage
    assert residual > 0 and residual**2 > 4*scaled_defect*leakage
    assert 1/(1+(10**5-1)*matrix_fraction) > plateau


def sparse_states():
    F, b, a = Q(1, 10**7), Q(1, 4000), Q(1, 10**9)
    q, h, contrast = Q(1, 400**2), Q(1, 10**4), 10**24
    A = sp.diag(a, m, k-F-a)
    shift = sp.diag(0, b, -b)/sp.sqrt(q)
    states = [A, A+shift, A-shift]
    weights = [1-q, q/2, q/2]
    C = B-F*projector(x)
    S = 2*F*b*b
    M = F*sum(weight*((C-W)**2).trace() for W, weight in zip(states, weights))
    assert M == 2*F*((F+a)**2+b*b)
    assert all(W.is_positive_definite and W.trace() == 1-F for W in states)
    assert M/(1-h*h) < (1+Q(1, 2*10**6))*S

    mean = [A[1, 1], A[2, 2]]
    loading = [m, k]
    central = sp.Matrix([v*b*b/(u*u+b*b) for u, v in zip(mean, loading)])
    fluct = sp.Matrix([v*b*u/(u*u+b*b) for u, v in zip(mean, loading)])
    energy = F*(central.norm()**2+fluct.norm()**2)
    assert energy == F*b*b*sum(v*v/(u*u+b*b) for u, v in zip(mean, loading))
    assert energy > (1-Q(19, 10**7))*S
    assert sp.sqrt(q)+(F+a)/b < Q(3, 1000)
    assert (central.norm()+sp.sqrt(q)*fluct.norm())/sp.sqrt(energy/F) < Q(4, 1000)

    # The physical normal stack averages the transverse coating responses.
    tangential = 0
    for weight, W in zip(weights, states):
        values = [1+F*(contrast-1)/(1+(contrast-1)*W[i, i]) for i in (1, 2)]
        tangential += weight*(m*m*values[0]+k*k*values[1])
    assert tangential/contrast < S/10**6
    center = (1-q)*F*((C-A)**2).trace()
    assert center/M < Q(2, 10**7)

    c = b/sp.sqrt(q)
    loading_norm = (B*B).trace()
    Vdiag = [v*u/(u*u+c*c) for u, v in zip(mean, loading)]
    two_state_cost = F*q*c*c*sum(v*v/(u*u+c*c) for u, v in zip(mean, loading))
    finite_cost = two_state_cost+(loading_norm+F*(1-F)*max(Vdiag)**2)/contrast
    assert two_state_cost < Q(86055, 100000)*S and finite_cost < Q(861, 1000)*S
    assert max(v/W[i, i] for W in states for i, v in zip((1, 2), loading)) <= Q(5, 2)
    assert (loading_norm+F*(1-F)*Q(5, 2)**2)/contrast < S/10**10
    Nlow = (1-Q(2, 10**6))*S
    P = (C*C).trace()+F*(1-F)
    assert 2*(3*S/10**6+center+P/contrast)/Nlow < Q(7, 10**6)
    assert 1-finite_cost/Nlow > Q(138, 1000)


def varying_axial_coating():
    F, c, q = Q(1, 10**7), Q(1, 10), Q(1, 160000)
    a0, a1, contrast = Q(1, 10**18), F, 10**24
    b2 = c*c*q
    S = 2*F*b2
    center = 2*F*(1-q)*(F+a0)**2
    M = center+2*F*(b2+q*(F+a1)**2)
    assert center/M < Q(2, 10**7)
    assert M/(1-Q(1, 10**8)) < (1+Q(1, 2*10**6))*S
    axial_mean = (1-q)*a0+q*a1
    variance_z = b2+q*(1-q)*(a1-a0)**2
    relaxed = F*(m*m*b2/(m*m+b2)+k*k*variance_z/((k-F-axial_mean)**2+variance_z))
    assert relaxed > Q(99999894, 10**8)*S

    field0 = 1/(1+(contrast-1)*a0)
    field1 = 1/(1+(contrast-1)*a1)
    mean_field = (1-q)*field0+q*field1
    rare_field = field1/mean_field
    assert rare_field < Q(11, 10**12)
    assert (1-q)*(field0/mean_field-1)**2+q*(rare_field-1)**2 > Q(62, 10**7)
    axial_high = (1+F*(contrast-1)*mean_field)/contrast
    determinant_bound = sp.sqrt(axial_high/mean_field)*relaxed/(2*sp.sqrt(m*k))
    # Concavity bounds the averaged square roots of the two rare determinants.
    assert F*q*c*sp.sqrt(rare_field) < determinant_bound/25
    assert min(m-c, k-F-a0, k-F-a1-c) >= Q(1, 15)
    assert (m*m+k*k)*(1+15*F)/contrast < S/10**6
    matrix_bound = m*m+k*k+F
    leak = Q(14, 10**6)
    assert 3*matrix_bound/(contrast*S) < leak**2
    assert m*k*(1-leak)/(c*(c+F+a1)) > Q(138, 10)

    # Each transverse current has its own part of the center as a return.
    weights = [(1-q)*Q(5, 6), (1-q)*Q(1, 6), q/2, q/2]
    values_y = [m, m, m+c, m-c]
    values_z = [k-F-a0, k-F-a0, k-F-a1-c, k-F-a1+c]
    currents, energies = [], []
    for center_index, (load, values) in enumerate(((m, values_y), (k, values_z))):
        active = [center_index, 2, 3]
        first = sum(weights[i]*values[i] for i in active)
        second = sum(weights[i]*values[i]**2 for i in active)
        current = [load*(1-values[i]*first/second) if i in active else 0 for i in range(4)]
        energy = F*sum(w*j*j for w, j in zip(weights, current))
        assert energy == F*load*sum(w*j for w, j in zip(weights, current))
        assert sum(w*j*u for w, j, u in zip(weights, current, values)) == 0
        assert all(abs(abs(current[i])-c) < Q(1, 10**6) for i in (2, 3))
        currents.append(current)
        energies.append(energy)
    model = sum(energies)
    assert Q(999998500018, 10**12) < model/S < Q(999998500020, 10**12)
    assert Q(16599, 10**10) < M/model-1 < Q(16601, 10**10)
    assert all(currents[0][i]*currents[1][i] < 0 for i in (2, 3))
    # Jensen on the two rare signs bounds their mean square root of the determinant.
    product = sum(abs(currents[0][i]*currents[1][i]) for i in (2, 3))/2
    budget2 = axial_high*energies[0]*energies[1]/(mean_field*m*k)
    assert (F*q)**2*rare_field*product < Q(38, 1000)**2*budget2
    line_bound = sum(load**2*(load**2+F*(1-F))/(load-limit)**2
                     for load, limit in ((m, c), (k, c+2*F)))
    assert line_bound < Q(1071, 1000) and line_bound/contrast < S/10**10


def verify():
    t = Q(1, 10**5)
    s, nz = 2*t*t/(1+t**4), (1-t**4)/(1+t**4)
    n = s*x+nz*z
    F = Q(1, 2)
    A = B-F*projector(n)+2*s*s*(projector(x)-projector(z))
    u = A*(nz*x-s*z)
    fluct = t**3*(projector(y)-projector(u))
    check_readings(F, n, A+fluct, A-fluct, Q(1, 10**30), 10**40, 1)

    F, b = Q(1, 10**7), Q(1, 4000)
    A = sp.diag(0, m, k-F)
    fluct = sp.diag(0, b, -b)
    check_readings(F, x, A+fluct, A-fluct, Q(1, 8*10**13), 10**24, 2)
    sparse_states()
    varying_axial_coating()


if __name__ == "__main__":
    verify()
    print("Verified the finite readings, phase replacement, Hall and clearance "
          "bounds, sparse-state cuts, and the coating with a varying axial field.")
