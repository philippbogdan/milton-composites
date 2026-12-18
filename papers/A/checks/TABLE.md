# Every printed number and identity, and the check that recomputes it

Rows are in the order of the paper. Run `checks/run.sh` from the folder of paper.tex; each check prints one line with its identifier. Files are in `checks/py/`.

| Where in the paper | Value or identity | Check | Runs in |
|---|---|---|---|
| Abstract | 2 coupled potentials (Problems 2 and 1) | I.4 | `s1_intro.py` `cited_counts` |
| Abstract | volume fraction 11/25 | I.3 | `s1_intro.py` `cuts` |
| Abstract | Cao: 16 potentials, R^{2x32}; ours: 2 potentials, R^{2x4} | I.4 | `s1_intro.py` `cited_counts` |
| Abstract | 1 potential: each cell of every pair of positive definite planar phases has the effective tensor of an explicit laminate of rank at most two | O.4 | `s6_one.py` `theorem_one` |
| Sec. 1, Figure 1 caption | in the cell R = 0 | P5.5 | `s3_p5.py` `hero_points` |
| Sec. 1, Figure 1 caption | in every laminate R >= 1/225 | P5.9 | `s3_p5.py` `step4` |
| Sec. 1, text | checkerboard sqrt(x) I | I.2 | `s1_intro.py` `table_board` |
| Sec. 1, text before Table 1 | phi = (3 - sqrt 5)/6, equal shares, tensor 2I at x = 4 | I.1 | `s1_intro.py` `table_one` |
| Sec. 1, Table 1, row x = 4 | laminate 2 along e1, 2 along e2 | I.1 | `s1_intro.py` `table_one` |
| Sec. 1, Table 1, checkerboard columns | 2, 2 and 3, 3 | I.2 | `s1_intro.py` `table_board` |
| Sec. 1, Table 1, row x = 9 | laminate 81/29 along e1, 29/9 along e2 | I.1 | `s1_intro.py` `table_one` |
| Sec. 1, Results | cuts at 2/5 of the width and 1/5 of the height | I.3 | `s1_intro.py` `cuts` |
| Sec. 1, Results | no laminate of the same fraction within 5e-31 | P2.11 | `s4_p2.py` `p2_margins` |
| Sec. 1, Results | for a second explicit pair no laminate of any fraction comes that near | P2.14 | `s4_p2.py` `p2_free` |
| Sec. 1, Results | Cao: 32 columns and 16 potentials | I.4 | `s1_intro.py` `cited_counts` |
| Sec. 1, Conventions | J = [[0,-1],[1,0]] | S.5 | `s2_setup.py` `conventions` |
| Sec. 2, (eq:sum) | sum_j Pi_j phi = phi - <phi> | S.2 | `s2_setup.py` `projections` |
| Sec. 2, Effective tensor | (eq:min) is the layering formula on laminates | S.4 | `s2_setup.py` `min_is_layering` |
| Sec. 2, after (eq:moments) | mu has total mass f(1-f) <= 1/4 | S.3 | `s2_setup.py` `moments` |
| Sec. 2, (eq:cs) | \|K(a,b)\| <= mu(\|a\|^2)^(1/2) mu(\|b\|^2)^(1/2) | S.3 | `s2_setup.py` `moments` |
| Sec. 2, The four rectangles | chi = xi1 + xi2 - 2 xi1 xi2, f0 = 11/25 | S.1 | `s2_setup.py` `four_rectangles` |
| Sec. 3, (eq:Phi) | Phi = 9 + 27f + 175 mu(p) + 5175 mu(r) + 7500 K(p,r) | P5.1 | `s3_p5.py` `res_algebra` |
| Sec. 3, Lemma lem:res, (eq:R) | <(1-chi)rho0^2 + chi rho1^2> = 9 + 27f + 175 muY + 5175 muZ + 7500 KYZ | P5.2 | `s3_p5.py` `res_random` |
| Sec. 3, Lemma lem:res | iota1, iota2 the indicators of e1, e2: Phi_sq(iota1, iota2) = 0 | P5.3 | `s3_p5.py` `cell_residual` |
| Sec. 3, proof of Lemma lem:res | <Y> = <Z> = <YZ> = 0, <Y^2> = 625 muY, <chi Y> = 25 muY | P5.1 | `s3_p5.py` `res_algebra` |
| Sec. 3, proof of Lemma lem:res | <rho0^2> = 625 muY + 5625 muZ + 9 | P5.1 | `s3_p5.py` `res_algebra` |
| Sec. 3, proof of Lemma lem:res | rho1^2 - rho0^2 = (6Z-9)(2Y-3) = 12YZ - 18Y - 18Z + 27 | P5.1 | `s3_p5.py` `res_algebra` |
| Sec. 3, proof of Lemma lem:res | <chi(rho1^2 - rho0^2)> = 7500 K - 450 muY - 450 muZ + 27 f | P5.1 | `s3_p5.py` `res_algebra` |
| Sec. 3, proof of Lemma lem:res | Y = 25(1/5 + 3/5 xi1 - 11/25) = 15 xi1 - 6 | P5.3 | `s3_p5.py` `cell_residual` |
| Sec. 3, proof of Lemma lem:res | Z = 25(2/5 + 1/5 xi2 - 11/25) = 5 xi2 - 1 | P5.3 | `s3_p5.py` `cell_residual` |
| Sec. 3, proof of Lemma lem:res | rho0 = 15(xi1 - xi2), rho1 = 15(xi1 + xi2 - 1) | P5.3 | `s3_p5.py` `cell_residual` |
| Sec. 3, after Lemma lem:res | mu_sq(iota1) = 54/625 | P5.4 | `s3_p5.py` `cell_moments` |
| Sec. 3, after Lemma lem:res | mu_sq(iota2) = 4/625 | P5.4 | `s3_p5.py` `cell_moments` |
| Sec. 3, after Lemma lem:res | K_sq(iota1,iota2) = -144/15625 | P5.4 | `s3_p5.py` `cell_moments` |
| Sec. 3, after Lemma lem:res | 9 + 297/25 + 378/25 + 828/25 - 1728/25 = 0 | P5.4 | `s3_p5.py` `cell_moments` |
| Sec. 3, Figure 3 caption | the point (Z, Y): 25 times the centred averages over the row and the column | P5.3 | `s3_p5.py` `cell_residual` |
| Sec. 3, Figure 3 caption | phase 0 on the line rho0 = 0, phase 1 on the line rho1 = 0, R = 0 | P5.5 | `s3_p5.py` `hero_points` |
| Sec. 3, Lemma lem:tree | all p, r >= 0 with p + r <= 1 | P5.11 | `s3_p5.py` `tree_weighted` |
| Sec. 3, Lemma lem:tree and (eq:Rbound) | Phi(p,r) >= 10/2213 > 1/225 | P5.9 | `s3_p5.py` `step4` |
| Sec. 3, (eq:Rbound) | R >= 10/2213 for every assignment of classes | P5.10 | `s3_p5.py` `tree_per_assignment` |
| Sec. 3, Step 1 | X = 25f - 11 + 25 sum_{j in X} Pi_j chi; the root point (25f - 11, 0, 0) | P5.6 | `s3_p5.py` `poly_P` |
| Sec. 3, Step 1 | l = X + Y + Z = 25 chi - 11 on the leaves | P5.6 | `s3_p5.py` `poly_P` |
| Sec. 3, Step 1, (eq:jensen) | Gamma(25f - 11, 0, 0) <= <Gamma(X, Y, Z)> | P5.10 | `s3_p5.py` `tree_per_assignment` |
| Sec. 3, Step 2 of Lemma lem:tree | P = rho0 rho1 - 2(l-14) rho0 + (l+11) rho1 = -XY + 9XZ + 8YZ - 12X + 24Y - 36Z | P5.6 | `s3_p5.py` `poly_P` |
| Sec. 3, Step 2 | the coefficients -2 and 1 are the ones that cancel Y^2 and Z^2 | P5.6 | `s3_p5.py` `poly_P` |
| Sec. 3, Step 2 | phase 0 (l = -11): P = rho0(rho1 + 50); phase 1 (l = 14): P = rho1(rho0 + 25) | P5.6 | `s3_p5.py` `poly_P` |
| Sec. 3, Step 2 | phase 1 (l = 14): P = rho1(rho0 + 25) | P5.6 | `s3_p5.py` `poly_P` |
| Sec. 3, Step 2 | <P> = -12(25f - 11) | P5.6 | `s3_p5.py` `poly_P` |
| Sec. 3, Step 3 heading | <\|P\|> >= 5 | P5.10 | `s3_p5.py` `tree_per_assignment` |
| Sec. 3, Step 3 | b = P/10, omega = (2X/3, 4Y/3, 2Z) | P5.7 | `s3_p5.py` `slopes` |
| Sec. 3, Step 3 | Gamma = max(2\|b\|, 1 + b^2 - \|omega\|^2) in U, 2\|b\| outside | P5.8 | `s3_p5.py` `gamma_convex` |
| Sec. 3, Step 3 | (X,Y,Z) = (3/2 w1, 3/4 w2, 1/2 w3) | P5.7 | `s3_p5.py` `slopes` |
| Sec. 3, Step 3 | \|d_X P\| >= 12 - sqrt(333)/4 > 7.4 | P5.7 | `s3_p5.py` `slopes` |
| Sec. 3, Step 3 | \|d_Y P\| >= 24 - sqrt(73)/2 > 19.7 | P5.7 | `s3_p5.py` `slopes` |
| Sec. 3, Step 3 | \|d_Z P\| >= 36 - sqrt(873)/2 > 21.2 | P5.7 | `s3_p5.py` `slopes` |
| Sec. 3, Step 3 | second derivative 2(b'^2 - \|omega'\|^2), \|b'\| = \|dP\|/10 | P5.7 | `s3_p5.py` `slopes` |
| Sec. 3, Step 3 | \|omega'\| = 2/3, 4/3, 2 and 0.74 > 2/3, 1.97 > 4/3, 2.12 > 2 | P5.7 | `s3_p5.py` `slopes` |
| Sec. 3, Step 3 | at an endpoint: phi = 2 - \|omega\|^2 <= 2\|b\| or phi = b^2 <= 2\|b\| | P5.8 | `s3_p5.py` `gamma_convex` |
| Sec. 3, Step 3 | root: b = -6X/5, \|omega\| = 2\|X\|/3 <= \|b\| | P5.7 | `s3_p5.py` `slopes` |
| Sec. 3, Step 3 | root: Gamma >= 1 + b^2 - \|omega\|^2 >= 1 or Gamma = 2\|b\| >= 2; leaf: Gamma = \|P\|/5 | P5.7 | `s3_p5.py` `slopes` |
| Sec. 3, Step 3 | leaf: 11 <= \|l\| <= 7/4 \|omega\| | P5.7 | `s3_p5.py` `slopes` |
| Sec. 3, Step 4 | rho1 + 50 = Y + 3Z + 44, rho0 + 25 = Y - 3Z + 28 | P5.9 | `s3_p5.py` `step4` |
| Sec. 3, Step 4 | 44^2 + 28^2 + 2<Y^2> + 18<Z^2> <= 2720 + 18*625 f(1-f) <= 11065/2 | P5.9 | `s3_p5.py` `step4` |
| Sec. 3, Step 4 | <Y^2> + <Z^2> <= 625 \|\|chi - f\|\|^2 | P5.9 | `s3_p5.py` `step4` |
| Sec. 3, Step 4 | 25 <= (11065/2) R, so R >= 10/2213 | P5.9 | `s3_p5.py` `step4` |
| Sec. 3, Step 5 | E K_YZ = K(p,r) - sum_j p r <chi (Pi_j chi)^2> <= K(p,r) | P5.11 | `s3_p5.py` `tree_weighted` |
| Sec. 3, Step 5 | Phi(p,r) >= E R >= 10/2213 | P5.11 | `s3_p5.py` `tree_weighted` |
| Sec. 3, Figure 4, tick labels | on Y = Z = 0 the set U is \|X\| < 5/6 (ticks -5/6, 5/6) | P5.8 | `s3_p5.py` `gamma_convex` |
| Sec. 3, Figure 4 caption | Gamma on the line Y = Z = 0: convex and at least 1, also at f = 11/25 | P5.8 | `s3_p5.py` `gamma_convex` |
| Sec. 3, Lemma lem:probe | 0 < s < 1/2, 0 < eps <= 1/8, A_s = [[1,s],[s,1]], m_s = (v.n)^2/(1 + 2s n1 n2) | P5.13 | `s3_p5.py` `probe_laminates` |
| Sec. 3, (eq:probe) | e.(sigma* - A_s)e = eps f - eps^2 mu(m_s) + eps^3 K(m_s,m_s) + rho, \|rho\| <= 128 eps^4 | P5.13 | `s3_p5.py` `probe_laminates` |
| Sec. 3, proof of Lemma lem:probe | n.A_s n = 1 + 2s n1 n2, z = 1 - eps T(chi z) | P5.13 | `s3_p5.py` `probe_laminates` |
| Sec. 3, proof of Lemma lem:probe | 0 <= m_s <= \|v\|^2/(1-s) <= 4 | P5.13 | `s3_p5.py` `probe_laminates` |
| Sec. 3, proof of Lemma lem:probe | sum_{i>=3} (4 eps)^i = 64 eps^3/(1 - 4 eps) <= 128 eps^3 | P5.13 | `s3_p5.py` `probe_laminates` |
| Sec. 3, proof of Thm thm:p5 | the three sequences are bounded by 1, 1 and 4 | P5.15 | `s3_p5.py` `strip_bounds` |
| Sec. 3, proof of Thm thm:p5 | within 256 eps^4, eps = 2^-i, i >= 3 | P5.15 | `s3_p5.py` `strip_bounds` |
| Sec. 3, proof of Thm thm:p5 | \|1 + 2s n1 n2\| >= 1 - \|Re s\|, \|m_s\| <= 2/(1 - \|Re s\|) | P5.15 | `s3_p5.py` `strip_bounds` |
| Sec. 3, proof of Thm thm:p5 | \|mu(m_s)\| <= (1/2)(1-\|Re s\|)^-1, \|K(m_s,m_s)\| <= (1-\|Re s\|)^-2 | P5.15 | `s3_p5.py` `strip_bounds` |
| Sec. 3, proof of Thm thm:p5 | q = 2 n1 n2, alpha_L = (1 + L^2 q^2)^-1 | P5.16 | `s3_p5.py` `shear_algebra` |
| Sec. 3, proof of Thm thm:p5 | (1 + i L q)^-1 = alpha_L - i L q alpha_L | P5.16 | `s3_p5.py` `shear_algebra` |
| Sec. 3, proof of Thm thm:p5 | c_v = n1^2, n2^2, 1 + q | P5.16 | `s3_p5.py` `shear_algebra` |
| Sec. 3, proof of Thm thm:p5 | Re K(m_iL, m_iL) = K(c alpha, c alpha) - K(c L q alpha, c L q alpha) | P5.16 | `s3_p5.py` `shear_algebra` |
| Sec. 3, proof of Thm thm:p5 | p_L, r_L >= 0, p_L + r_L = alpha_L <= 1 | P5.17 | `s3_p5.py` `shear_bound` |
| Sec. 3, proof of Thm thm:p5 | (1+q) alpha_L = p_L + r_L + q alpha_L | P5.16 | `s3_p5.py` `shear_algebra` |
| Sec. 3, proof of Thm thm:p5 | kappa_{e1+e2} - kappa_e1 - kappa_e2 - 2K(p,r) = 2K(alpha, q alpha) + K(q alpha, q alpha) - beta_{e1+e2} + beta_e1 + beta_e2 | P5.16 | `s3_p5.py` `shear_algebra` |
| Sec. 3, proof of Thm thm:p5 | \|q alpha\| <= 1/(2L), mu(q^2 alpha^2) <= 1/(16 L^2), mu(alpha^2) <= 1/4 | P5.16 | `s3_p5.py` `shear_algebra` |
| Sec. 3, proof of Thm thm:p5 | c_v <= 1 for e1, e2 and <= 2 for e1+e2, so \|beta_e1+e2\| + \|beta_e1\| + \|beta_e2\| <= 6 mu((L q alpha)^2) | P5.16 | `s3_p5.py` `shear_algebra` |
| Sec. 3, proof of Thm thm:p5 | (L q alpha)^2 <= 4 L^2 q^2/((1+L^2q^2)(1+4L^2q^2)) = 4/3 (alpha_L - alpha_2L) | P5.16 | `s3_p5.py` `shear_algebra` |
| Sec. 3, (eq:pol) | \|2K(p,r) - (kappa sum)\| <= 1/(4L) + 1/(16 L^2) + 8 mu(alpha_L - alpha_2L) | P5.17 | `s3_p5.py` `shear_bound` |
| Sec. 3, proof of Thm thm:p5 | eta(L) = 1/(4L) + 1/(16L^2) + 8 mu_sq(alpha_L - alpha_2L) | P5.17 | `s3_p5.py` `shear_bound` |
| Sec. 3, proof of Thm thm:p5 | 1/225 <= Phi_sq(p_L, r_L) + 7500 eta(L) | P5.17 | `s3_p5.py` `shear_bound` |
| Sec. 3, proof of Thm thm:p5 | Phi_sq(p_L, r_L) -> Phi_sq(iota1, iota2) = 0 | P5.17 | `s3_p5.py` `shear_bound` |
| Sec. 4, Cao's theorem | N >= 16 | I.4 | `s1_intro.py` `cited_counts` |
| Sec. 4, (eq:pair) | U = (e1 e4), tau = [[0,1],[1,0]], L0 = diag(1,M,M,1), L1 = L0 + t U tau U^T | P2.1 | `s4_p2.py` `the_pair` |
| Sec. 4, after (eq:pair) | the coupling 2t d1u1 d2u2 | P2.1 | `s4_p2.py` `the_pair` |
| Sec. 4, after (eq:pair) | the phases differ by 2t d1u1 d2u2; L1 >= (1-t) I for M >= 1 | P2.1 | `s4_p2.py` `the_pair` |
| Sec. 4, Thm thm:p2 | N = 2, t = 10^-8, M = 10^20 | P2.1 | `s4_p2.py` `the_pair` |
| Sec. 4, Thm thm:p2 | \|\|L_* - L_*sq\|\| >= 5e-31 | P2.11 | `s4_p2.py` `p2_margins` |
| Sec. 4, Thm thm:p2 | L_*sq in G_{11/25} minus GL_{11/25} | P2.11 | `s4_p2.py` `p2_margins` |
| Sec. 4, Thm thm:p2 | n - 2 further uncoupled potentials of conductivity I | P2.13 | `s4_p2.py` `p2_more_potentials` |
| Sec. 4, (eq:sel) | p = n1^2/(n1^2 + M n2^2), r = n2^2/(M n1^2 + n2^2) | P2.2 | `s4_p2.py` `the_selectors` |
| Sec. 4, after (eq:sel) | 0 <= p <= n1^2, 0 <= r <= n2^2, p + r <= 1 | P2.2 | `s4_p2.py` `the_selectors` |
| Sec. 4, Lemma lem:exp, (eq:H) | L_* U a = U H a, H = I + tf tau - t^2 diag(mu(r), mu(p)) + t^3 K(p,r) tau + D, \|\|D\|\| <= t^4/(1-t) | P2.3 | `s4_p2.py` `exp_laminates` |
| Sec. 4, Lemma lem:exp | H a = a + tf tau a + t tau rho', \|rho'\| <= t\|a\|/(1-t) | P2.3 | `s4_p2.py` `exp_laminates` |
| Sec. 4, proof of Lemma lem:exp | the rest is at most sum_{i>=3} t^i \|a\| = t^3\|a\|/(1-t) | P2.3 | `s4_p2.py` `exp_laminates` |
| Sec. 4, proof of Lemma lem:exp | tau diag(mu(p), mu(r)) tau = diag(mu(r), mu(p)); rest <= t^3\|a\|/(1-t) | P2.3 | `s4_p2.py` `exp_laminates` |
| Sec. 4, (eq:loads) | u^ = (1/2 - 69t/100, 1/2 - 7t/300), v^ = (1/2, -1/2), O = u^u^T - v^v^T | P2.4 | `s4_p2.py` `loads_algebra` |
| Sec. 4, (eq:Psi) | k = 9t^3/2500 - 2t O12, c0 = tr O - 9t^3/7500 | P2.4 | `s4_p2.py` `loads_algebra` |
| Sec. 4, Lemma lem:test | \|Psi - Phi(p,r)/7500\| <= 4t for M >= 1, 0 < t <= 1/2 | P2.5 | `s4_p2.py` `test_constants` |
| Sec. 4, proof of Lemma lem:test | u.L_*u - v.L_*v = tr(OH) | P2.4 | `s4_p2.py` `loads_algebra` |
| Sec. 4, proof of Lemma lem:test | O11 = -69t/100 + (69t/100)^2 | P2.4 | `s4_p2.py` `loads_algebra` |
| Sec. 4, proof of Lemma lem:test | O22 = -7t/300 + (7t/300)^2 | P2.4 | `s4_p2.py` `loads_algebra` |
| Sec. 4, proof of Lemma lem:test | O12 = 1/2 - 107t/300 + 161t^2/10000 | P2.4 | `s4_p2.py` `loads_algebra` |
| Sec. 4, proof of Lemma lem:test | Psi = 3/2500 + 9f/2500 + 7mu(p)/300 + 69mu(r)/100 + 2 O12 K - t[(69/100)^2 mu(r) + (7/300)^2 mu(p)] + tr(OD)/t^3 | P2.4 | `s4_p2.py` `loads_algebra` |
| Sec. 4, proof of Lemma lem:test | \|2 O12 - 1\| <= t, \|K\| <= 1/4, mu <= 1/4, \|tr(OD)\| <= 2t^4 | P2.5 | `s4_p2.py` `test_constants` |
| Sec. 4, proof of Lemma lem:test | \|tr(OD)\| <= (\|u^\|^2 + \|v^\|^2)\|\|D\|\| <= 2t^4 | P2.5 | `s4_p2.py` `test_constants` |
| Sec. 4, proof of Lemma lem:test | t/4 + t/8 + 2t <= 4t | P2.5 | `s4_p2.py` `test_constants` |
| Sec. 4, Figure 5 caption | the mass 54/625 on the direction e1 | P5.4 | `s3_p5.py` `cell_moments` |
| Sec. 4, Lemma lem:cell | Phi_sq(p,r) <= 18750/sqrt(M) | P2.8 | `s4_p2.py` `cell_constants` |
| Sec. 4, proof of Lemma lem:cell | <Y^2> = 625 mu(p^2), <YZ> = 625 mu(pr), <Z^2> = 625 mu(r^2) | P2.8 | `s4_p2.py` `cell_constants` |
| Sec. 4, (eq:Phigen) | Phi(p,r) = <(1-chi)rho0^2 + chi rho1^2> + 625 mu(p + 9r - (p-3r)^2) | P2.8 | `s4_p2.py` `cell_constants` |
| Sec. 4, proof of Lemma lem:cell | residuals 25 T_{p-iota1} chi -+ 75 T_{r-iota2} chi, bound (25^2 + 75^2) mu((p-iota1)^2 + (r-iota2)^2) | P2.8 | `s4_p2.py` `cell_constants` |
| Sec. 4, proof of Lemma lem:cell | integrand 0 on the axes, at most p + 9r = (p-iota1) + 9(r-iota2); 0 <= p - iota1 <= 1, 0 <= r - iota2 <= 1 | P2.8 | `s4_p2.py` `cell_constants` |
| Sec. 4, proof of Lemma lem:cell | Phi_sq(p,r) <= 6875 mu(p-iota1) + 11875 mu(r-iota2) | P2.8 | `s4_p2.py` `cell_constants` |
| Sec. 4, proof of Lemma lem:cell | Fourier coefficient -2 F xi1(nu1) F xi2(nu2), modulus <= 2/(pi^2 \|nu1 nu2\|); interval coefficient <= 1/(pi\|m\|) | P2.8 | `s4_p2.py` `cell_constants` |
| Sec. 4, proof of Lemma lem:cell | 16/pi^4 sum 1/l^2 sum 1/(k^2 + M l^2) <= 8 zeta(3)/(pi^3 sqrt M) < 1/sqrt M | P2.8 | `s4_p2.py` `cell_constants` |
| Sec. 4, proof of Lemma lem:cell | int_0^inf (x^2 + M l^2)^-1 dx = pi/(2 sqrt(M) l) | P2.8 | `s4_p2.py` `cell_constants` |
| Sec. 4, proof of Lemma lem:cell | mu_sq(p - iota1) = sum \|F chi(nu)\|^2 nu1^2/(nu1^2 + M nu2^2), and the same for mu_sq(r - iota2) | P2.9 | `s4_p2.py` `cell_series` |
| Sec. 4, (eq:lamPsi) | Psi(L_*, f) >= 1/(225*7500) - 4t > 5.5e-7 for every laminate | P2.11 | `s4_p2.py` `p2_margins` |
| Sec. 4, (eq:cellPsi) | Psi(L_*sq, f0) <= 18750/(7500 sqrt M) + 4t < 4.1e-8 | P2.11 | `s4_p2.py` `p2_margins` |
| Sec. 4, proof of Thm thm:p2 | \|Psi(C) - Psi(C')\| <= (\|u\|^2 + \|v\|^2)\|\|C - C'\|\|/t^3 <= \|\|C - C'\|\|/t^3 | P2.11 | `s4_p2.py` `p2_margins` |
| Sec. 4, proof of Thm thm:p2 | (5.5e-7 - 4.1e-8) t^3 > 5e-31 | P2.11 | `s4_p2.py` `p2_margins` |
| Sec. 4, after the proof of Thm thm:p2 | any M >= 1e20 serves | P2.11 | `s4_p2.py` `p2_margins` |
| Sec. 4.3, Thm 5' | N = 2, t = 10^-8, M >= 10^40, L~0 = L0, L~1 = L1 + e2 x e2 + e3 x e3 | P2.14 | `s4_p2.py` `p2_free` |
| Sec. 4.3, Thm 5' | \|\|L~_* - L~_*sq\|\| >= 5e-31 | P2.14 | `s4_p2.py` `p2_free` |
| Sec. 4.3, after Thm 5' | Lean: free_fraction, large M, margin at least 3e-31 | L.6 | `s7_lean.py` `lean_further` |
| Sec. 4.3, proof of Thm 5' | e2 x e2 + e3 x e3 <= L1/M | P2.14 | `s4_p2.py` `p2_free` |
| Sec. 4.3, (eq:sandwich) | e.L_* e <= e.L~_* e <= (1 + 1/M) e.L_* e | P2.14 | `s4_p2.py` `p2_free` |
| Sec. 4.3, proof of Thm 5' | (M + chi) x^2 = M + chi + 2M(x-1) - 1/M + [(M + chi)(x-1)^2 + 2 chi (x-1) + 1/M], discriminant 4 - 4(M+1)/M < 0 | P2.14 | `s4_p2.py` `p2_free` |
| Sec. 4.3, (eq:reads) | f - 1/M <= e2.L~_* e2 - M <= f | P2.14 | `s4_p2.py` `p2_free` |
| Sec. 4.3, proof of Thm 5' | u.L_* u <= 1, v.L_* v <= 1, -t < k < 0 | P2.14 | `s4_p2.py` `p2_free` |
| Sec. 4.3, proof of Thm 5' | the two differences lie in [0, 1/M] and k(e2.L~_* e2 - M - f) in [0, t/M] | P2.14 | `s4_p2.py` `p2_free` |
| Sec. 4.3, proof of Thm 5' | \|S(L~_*) - (u.L_* u - v.L_* v + k f)\| <= 2/M | P2.14 | `s4_p2.py` `p2_free` |
| Sec. 4.3, proof of Thm 5' | the two bounds differ by at least 5.09e-31 - 4e-40 | P2.14 | `s4_p2.py` `p2_free` |
| Sec. 4.3, proof of Thm 5' | \|S(C) - S(C')\| <= (\|u\|^2 + \|v\|^2 + \|k\|)\|\|C - C'\|\| <= (1 + t)\|\|C - C'\|\| | P2.14 | `s4_p2.py` `p2_free` |
| Sec. 4.3, proof of Thm 5' | distance >= (5.09e-31 - 4e-40)/(1 + t) > 5e-31 | P2.14 | `s4_p2.py` `p2_free` |
| Sec. 5, Cao's theorem | R^{2x32} | I.4 | `s1_intro.py` `cited_counts` |
| Sec. 5, before Thm thm:p1 | calJ = diag(J, J), L^d = calJ L^-1 calJ^T | P1.1 | `s5_p1.py` `wells_written` |
| Sec. 5, Thm thm:p1 | t = 1e-8, M = 1e20, f0 = 11/25 | P1.4 | `s5_p1.py` `p1_margins` |
| Sec. 5, Thm thm:p1 | W_i(F) = F'.L_i F' + F''.L_i^d F'' + ik, F-bar' = u, F-bar'' = calJ p_*, p_* = (1 - t f0) v | P1.1 | `s5_p1.py` `wells_written` |
| Sec. 5, Thm thm:p1 | p_* = (1 - t f0) v | P1.1 | `s5_p1.py` `wells_written` |
| Sec. 5, Thm thm:p1 | B = 2 v.p_* + c0 | P1.2 | `s5_p1.py` `square` |
| Sec. 5, Thm thm:p1 | QW(F-bar) <= B + 6.1e-8 t^3 < B + 5.5e-7 t^3 <= RW(F-bar) | P1.4 | `s5_p1.py` `p1_margins` |
| Sec. 5, Thm thm:p1 | the gap exceeds 4.8e-31 | P1.4 | `s5_p1.py` `p1_margins` |
| Sec. 5, after Thm thm:p1 | varpi = (1 - 11t/25)/2 | P1.1 | `s5_p1.py` `wells_written` |
| Sec. 5, after Thm thm:p1 | W_0 written out | P1.1 | `s5_p1.py` `wells_written` |
| Sec. 5, after Thm thm:p1 | W_1 = W_0 + 2t F11 F22 + (t^2(F23^2 + F14^2) + 2t F23 F14)/(1 - t^2) + k | P1.1 | `s5_p1.py` `wells_written` |
| Sec. 5, after Thm thm:p1 | F-bar = [[1/2 - 69t/100, 0, 0, varpi], [0, 1/2 - 7t/300, varpi, 0]] | P1.1 | `s5_p1.py` `wells_written` |
| Sec. 5, Lemma lem:dual | the phases L0^d, L1^d have the effective tensor calJ L_*^-1 calJ^T | P1.3 | `s5_p1.py` `dual_lemma` |
| Sec. 5, (eq:square) | u.L_*u + p_*.L_*^-1 p_* + kf = B + t^3 Psi + (p_* - L_*v).L_*^-1(p_* - L_*v) | P1.2 | `s5_p1.py` `square` |
| Sec. 5, proof of Thm thm:p1 | calJ p_*.calJ L_*^-1 calJ^T calJ p_* = p_*.L_*^-1 p_* | P1.2 | `s5_p1.py` `square` |
| Sec. 5, proof of Thm thm:p1 | weighted mean of W over the leaves >= B + 5.5e-7 t^3 | P1.5 | `s5_p1.py` `rw_lower` |
| Sec. 5, proof of Thm thm:p1 | RW(F-bar) >= V(F-bar) >= B + 5.5e-7 t^3 | P1.5 | `s5_p1.py` `rw_lower` |
| Sec. 5, proof of Thm thm:p1 | QW(F-bar) <= B + t^3 Psi(L_*sq, f0) + (p_* - L_*sq v).L_*sq^-1(p_* - L_*sq v) | P1.4 | `s5_p1.py` `p1_margins` |
| Sec. 5, proof of Thm thm:p1 | tau v^ = -v^, L_*sq v = p_* + t U tau rho', \|rho'\| <= t/(1-t) | P1.4 | `s5_p1.py` `p1_margins` |
| Sec. 5, proof of Thm thm:p1 | last term <= t^4/(1-t)^3 <= 2t^4, 2t^4 = 2e-8 t^3 | P1.4 | `s5_p1.py` `p1_margins` |
| Sec. 5, proof of Thm thm:p1 | L_*sq >= (1-t) I; QW(F-bar) <= B + 6.1e-8 t^3 | P1.4 | `s5_p1.py` `p1_margins` |
| Sec. 5, proof of Thm thm:p1 | (5.5e-7 - 6.1e-8) t^3 > 4.8e-31 | P1.4 | `s5_p1.py` `p1_margins` |
| Sec. 5, proof of Cor cor:hom | add 1 + \|k\|: c_i >= 1; 0 < eps <= 1 | P1.6 | `s5_p1.py` `corollary` |
| Sec. 5, proof of Cor cor:hom | min_i Q_i^eps(F + e/eps) = (2M/eps) e.F + M/eps^2 + W^eps(F) | P1.6 | `s5_p1.py` `corollary` |
| Sec. 5, proof of Cor cor:hom | q_i(F) >= \|F\|^2/M, W >= (1 + \|F\|^2)/M | P1.6 | `s5_p1.py` `corollary` |
| Sec. 5, proof of Cor cor:hom | \|W^eps - W\| <= max c_i (2 eps\|F\| + eps^2\|F\|^2) <= 2 eps max c_i (1 + \|F\|^2) | P1.6 | `s5_p1.py` `corollary` |
| Sec. 5, proof of Cor cor:hom | (1 - gamma) W <= W^eps <= (1 + gamma) W, gamma = 2 eps M max c_i | P1.6 | `s5_p1.py` `corollary` |
| Sec. 5, proof of Cor cor:hom | gamma = 2 eps M max c_i, RW^eps - QW^eps >= RW - QW - gamma(RW + QW) | P1.6 | `s5_p1.py` `corollary` |
| Sec. 5, An explicit pair | Q0 = q0 + c h^2 F21^2, Q1 = q1, F_* = F-bar + e/h, with c = -k and h = 1e-34 | P1.7 | `s5_p1.py` `explicit_pair` |
| Sec. 5, An explicit pair | RW_h(F_*) - QW_h(F_*) > 4.8e-31 | P1.7 | `s5_p1.py` `explicit_pair` |
| Sec. 5, An explicit pair | U(F + e/h) = affine + min(q0 + c(1 + h F21)^2, q1), W - k = min(q0 + c, q1) | P1.7 | `s5_p1.py` `explicit_pair` |
| Sec. 5, An explicit pair | \|c(1 + hx)^2 - c\| <= 2h(q0 + c) for q0 >= x^2, 0 < c <= 1 | P1.7 | `s5_p1.py` `explicit_pair` |
| Sec. 5, An explicit pair | (1-2h)(b_R-k) - (1+2h)(b_Q-k) = 4.89e-31 - 2h(b_R+b_Q-2k), b_R+b_Q-2k < 4 | P1.7 | `s5_p1.py` `explicit_pair` |
| Sec. 5, An explicit pair | the gap is more than 4.88e-31 | P1.7 | `s5_p1.py` `explicit_pair` |
| Sec. 5, An explicit pair | \|F_*\|^2 = \|F-bar\|^2 + 1e68 with \|F-bar\|^2 < 1, and at F_*/\|F_*\| the gap is at least 4.88e-31/(1 + 1e68) > 4.8e-99 | P1.7 | `s5_p1.py` `explicit_pair` |
| Sec. 5, An explicit pair | Lean: homogeneous_gap, large M, gap above 3e-31 | L.6 | `s7_lean.py` `lean_further` |
| Sec. 6, before Thm thm:one | a_- <= a_+ the smaller and the larger of det A, det B | O.1 | `s6_one.py` `lemma_Y_laminates` |
| Sec. 6, before Thm thm:one | g = 1 - f, Delta = B - A, V = gA + fB, S = fA + gB | O.1 | `s6_one.py` `lemma_Y_laminates` |
| Sec. 6, Thm thm:one | every cell has the tensor of a laminate of rank at most two with fraction f | O.4 | `s6_one.py` `theorem_one` |
| Sec. 6, (eq:Gf) | G_f = GL_f = closure of {V - fg Delta (S+Y)^-1 Delta : Y > 0, a_- <= det Y <= a_+} | O.4 | `s6_one.py` `theorem_one` |
| Sec. 6, after Thm thm:one | both lemmas hold verbatim for cells periodic on any lattice, frequencies in the dual lattice | O.8 | `s6_one.py` `other_lattices` |
| Sec. 6, after Thm thm:one | x -> Px replaces sigma by P sigma P^T/\|det P\| | O.6 | `s6_one.py` `side_claims` |
| Sec. 6, Relation to the earlier results | x -> Px maps a geometry periodic on a lattice to one on the image lattice and replaces sigma by P sigma P^T/\|det P\| | O.8 | `s6_one.py` `other_lattices` |
| Sec. 6, Relation to the earlier results | a suitable P makes A and B diagonal together | O.8 | `s6_one.py` `other_lattices` |
| Sec. 6, proof of Lemma lem:Y | zeta(n_j Pi_j chi) = n_j \|\|Pi_j chi\|\|^2/(fg) | O.1 | `s6_one.py` `lemma_Y_laminates` |
| Sec. 6, Lemma lem:Y, (eq:CY) | sigma_* = V - fg Delta (S + Y)^-1 Delta and a_- <= det Y <= a_+ | O.1 | `s6_one.py` `lemma_Y_laminates` |
| Sec. 6, proof of Lemma lem:Y | the energy split e.Ve + 2fg e.Delta z + fg z.Sz + <w°.sigma w°> | O.1 | `s6_one.py` `lemma_Y_laminates` |
| Sec. 6, proof of Lemma lem:Y | e.sigma_* e = e.Ve - fg e.Delta (S+Y)^-1 Delta e | O.1 | `s6_one.py` `lemma_Y_laminates` |
| Sec. 6, proof of Lemma lem:Y | sigma^d = J sigma^-1 J^T = sigma/det sigma | O.1 | `s6_one.py` `lemma_Y_laminates` |
| Sec. 6, proof of Lemma lem:Y | Y^d = J Y^-1 J^T = Y/det Y | O.1 | `s6_one.py` `lemma_Y_laminates` |
| Sec. 6, proof of Lemma lem:Y | J D^{-1} J^T = D/det D | S.5 | `s2_setup.py` `conventions` |
| Sec. 6, Lemma lem:rank2 | a_- <= det Y <= a_+, lambda in [0, 1], D_0 = A, D_1 = B | O.9 | `s6_one.py` `lemma_rank2_ends` |
| Sec. 6, Lemma lem:rank2 | lambda with det D_lambda = det Y; n perp (Y + D) m; d = m.Ym/m.(Y+D)m | O.3 | `s6_one.py` `lemma_rank2` |
| Sec. 6, Lemma lem:rank2 | alpha = (1-d)(1-lambda), beta = (1-d) lambda, roots of phi^2 - (1 + f beta - g alpha) phi + f beta, theta = (phi2 - f)/(phi2 - phi1) | O.3 | `s6_one.py` `lemma_rank2` |
| Sec. 6, Lemma lem:rank2 | 0 <= phi1 < f < phi2 <= 1, 0 < theta < 1; tensor V - fg Delta (S+Y)^-1 Delta | O.3 | `s6_one.py` `lemma_rank2` |
| Sec. 6, Lemma lem:rank2 | phi1 = 0 only for lambda = 0, phi2 = 1 only for lambda = 1; a fraction 0 or 1 is a pure phase | O.9 | `s6_one.py` `lemma_rank2_ends` |
| Sec. 6, proof of Lemma lem:rank2 | m.(Y + D)m > 0, n and m independent, 0 < d < 1 | O.3 | `s6_one.py` `lemma_rank2` |
| Sec. 6, proof of Lemma lem:rank2 | q(0) = f beta, q(1) = g alpha, q(f) = -fg(1 - alpha - beta) = -fgd | O.7 | `s6_one.py` `rank2_algebra` |
| Sec. 6, proof of Lemma lem:rank2 | beta = 0 only for lambda = 0, alpha = 0 only for lambda = 1 | O.9 | `s6_one.py` `lemma_rank2_ends` |
| Sec. 6, (eq:ids) | phi1 phi2 = f beta, psi1 psi2 = g alpha, theta(1-theta) delta^2 = fgd, theta phi1 + (1-theta) phi2 = f | O.7 | `s6_one.py` `rank2_algebra` |
| Sec. 6, proof of Lemma lem:rank2 | leaf weights theta psi1, theta phi1, (1-theta) psi2, (1-theta) phi2 and the four leaf fields | O.7 | `s6_one.py` `rank2_algebra` |
| Sec. 6, (eq:en4) | energy e.Ve + 2fg e.Delta z + fg z.Sz + theta(1-theta)(alpha r_A.A r_A + beta r_B.B r_B) | O.7 | `s6_one.py` `rank2_algebra` |
| Sec. 6, proof of Lemma lem:rank2 | admissibility: r_B - r_A \|\| m, z - (d/delta) r_A \|\| m, delta z + alpha r_A + beta r_B \|\| n; l = delta(x/d n - y/(1-d) m) | O.3 | `s6_one.py` `lemma_rank2` |
| Sec. 6, proof of Lemma lem:rank2 | lambda = 0 or 1: one leaf of weight zero, the three conditions stand, same tensor | O.9 | `s6_one.py` `lemma_rank2_ends` |
| Sec. 6, proof of Lemma lem:rank2 | alpha r_A + beta r_B = (1-d) l, l = (1-lambda) r_A + lambda r_B | O.7 | `s6_one.py` `rank2_algebra` |
| Sec. 6, proof of Lemma lem:rank2 | T(xn + ym) = eta x n - y m/eta, eta^2 = (1-d)/d = m.Dm/m.Ym, T^T D T = Y | O.3 | `s6_one.py` `lemma_rank2` |
| Sec. 6, proof of Lemma lem:rank2 | minimum theta(1-theta)(1-d) l.Dl = fg (Tz).D(Tz); det T = -1; tensor V - fg Delta (S+Y)^-1 Delta | O.3 | `s6_one.py` `lemma_rank2` |
| Sec. 6, proof of Thm thm:one | C(Y) is in L for every Y > 0 with a_- <= det Y <= a_+, the ends included | O.4 | `s6_one.py` `theorem_one` |
| Sec. 6, proof of Thm thm:one | a stratified cell has the simple-laminate tensor V - fg Delta m m^T Delta/(m.Sm) | O.1 | `s6_one.py` `lemma_Y_laminates` |
| Sec. 6, proof of Thm thm:one | Y_eps = eps m m^T + (c/eps) m^perp m^perp^T, (S + Y_eps)^-1 -> m m^T/(m.Sm) | O.6 | `s6_one.py` `side_claims` |
| Sec. 6, proof of Thm thm:one | checkerboard of A = I, B = 4I: sigma_* = 2I | O.5 | `s6_one.py` `checkerboard_example` |
| Sec. 6, proof of Thm thm:one | simple laminate at f = 1/2: eigenvalues 8/5 and 5/2 | O.5 | `s6_one.py` `checkerboard_example` |
| Sec. 6, proof of Thm thm:one | (eq:CY) gives Y = 2I | O.5 | `s6_one.py` `checkerboard_example` |
| Sec. 6, proof of Thm thm:one | Y = 2I, lambda = 1/2, D = diag(8/5, 5/2), n = e2, d = 5/9, alpha = beta = 2/9, phi^2 - phi + 1/9, theta = 1/2 | O.5 | `s6_one.py` `checkerboard_example` |
| Sec. 6, proof of Thm thm:one | phi1 = (3 - sqrt 5)/6, the laminate of Figure 2 | O.5 | `s6_one.py` `checkerboard_example` |
| Sec. 6, proof of Thm thm:one | conductivities x(a+b)/(2ab) along e1, 2ab/(a+b) along e2 | I.1 | `s1_intro.py` `table_one` |
| Sec. 6, proof of Thm thm:one | a + b = x + 1, ab = x + (x-1)^2/9, conductivities x(a+b)/(2ab), 2ab/(a+b) | I.1 | `s1_intro.py` `table_one` |
| Sec. 7, text | the definitions and statements are printed line for line from seven files | L.4 | `s7_lean.py` `lean_verbatim` |
| Sec. 7, Planar.lean | def t := 1/10^8, def f0 := 11/25 | L.1 | `s7_lean.py` `lean_constants` |
| Sec. 7, def phase | (F 0 0)^2 + M (F 0 1)^2 + M (F 1 0)^2 + (F 1 1)^2 + (if b then 2t F 0 0 F 1 1) | L.2 | `s7_lean.py` `lean_phase` |
| Sec. 7, P2.lean | exists M, 1 <= M | L.1 | `s7_lean.py` `lean_constants` |
| Sec. 7, def mean | let p := (1 - t f0)/2; ![![1/2 - 69t/100, 0], ![0, 1/2 - 7t/300], ![0, p], ![p, 0]] | L.3 | `s7_lean.py` `lean_mean` |
| Sec. 7, def wells | min (L false F) (L true F + k) | L.3 | `s7_lean.py` `lean_mean` |
| Sec. 7, after the Lean code | the names not defined above are defined in Transport.lean and TransportCell.lean | L.5 | `s7_lean.py` `lean_commentary` |
| Sec. 7, after the Lean code | cellPower: closure of the span of nu cos(2 pi nu.x), nu sin(2 pi nu.x), nu in Z^2 | L.5 | `s7_lean.py` `lean_commentary` |
| Sec. 7, after the Lean code | square = {chi_sq = 1}, carrying the label true | L.5 | `s7_lean.py` `lean_commentary` |
| Sec. 7, after the Lean code | in treeLaw and P2.Answer the bound t is a tree | L.5 | `s7_lean.py` `lean_commentary` |
| Sec. 7, after the Lean code | u, v, k of (eq:loads), (eq:Psi), and law M i = q_i with M free | L.6 | `s7_lean.py` `lean_further` |
| Sec. 7, after the Lean code | marked M = (L~0, L~1), probe = e2, score M = S, competitors M = the laminates of every fraction | L.6 | `s7_lean.py` `lean_further` |
| Sec. 7, after the Lean code | H M = (Q0, Q1), W M = W_h, mean+shift = F_* | L.6 | `s7_lean.py` `lean_further` |
| Sec. 7, What they cover | P2.Answer: N = 2, t = 1e-8, some M >= 1; M = 1e20, 5e-31, convex combinations, N > 2 not formal | L.1 | `s7_lean.py` `lean_constants` |
| Sec. 7, What they cover | free_fraction: every sufficiently large M, margin 3e-31 in S, closed convex hull, all fractions | L.6 | `s7_lean.py` `lean_further` |
| Sec. 7, What they cover | homogeneous_gap: every sufficiently large M, RW_h(F_*) - QW_h(F_*) > 3e-31 | L.6 | `s7_lean.py` `lean_further` |
