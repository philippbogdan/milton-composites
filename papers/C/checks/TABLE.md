# Every printed number and identity, and its check

`sh checks/run.sh` runs all of them and prints one line for each, PASS or FAIL. Numbers of sections, results, equations and figures are those of paper.pdf.

| # | Where | Printed number or identity | Check |
|---|---|---|---|
| 1 | Abstract and its table; Thm 5(b); Figure 1 | a planar sheet of incompressible solid with voids can have kappa_* = 0 and mu_* = 9mu/10 (one sheet of fraction 19/20); every stippled value of Figure 1 occurs in one sheet | s8_p11, s1_p11_numbers |
| 2 | Abstract and its table; Thm 5(c) | at kappa_* = 0 any mu_* < mu occurs: the supremum, which exceeds 0.8528mu and so 4mu/5, is mu | s8_p11, s1_p11_numbers |
| 3 | Abstract and its table; Thm 3 | for a void or rigid phase the pairs (kappa_*, mu_*) at fixed f fill the rectangle cut out by the Hashin-Shtrikman bounds | s8_rect_ends_exact, s8_rect_ends_direct, s8_rect_hashin_shtrikman |
| 4 | Abstract and its table; Thm 4 | with void every pair 0 <= kappa_* < kappa, 0 < mu_* < mu is the pair of one isotropic cell, so sup(mu_* - c kappa_*) = mu for every c > 0, never attained | s8_p9 |
| 5 | Sec 1, before (1.1) | C eps = 2mu dev eps + kappa (tr eps) I; dev eps = eps - (1/d)(tr eps) I | s1_C_eigenvalues |
| 6 | Sec 1, definition of J_n, N_n | N_n = J_n^perp = {H : Hn = 0} | s2_N_is_J_perp |
| 7 | Sec 1, after J_n, N_n | across an interface of normal n a compatible strain jumps by an element of J_n | s1_jump_spaces |
| 8 | Sec 1, (1.2) | B_f(Pi) = D^{1/2}[Id - q(Pi + q Id)^{-1}]D^{1/2}, q = (1-f)/f, attained by sequential laminates | s3_upper_recursion |
| 9 | Sec 1, after (1.2) | for a single direction B_f(Pi_n) = f D^{1/2} Pi_n D^{1/2}, the simple laminate of normal n; it vanishes on the loads in L_n and equals fD on the loads F with DF perpendicular to L_n | s1_single_direction (against (3.2) and against layered discrete cells) |
| 10 | Sec 1.1, Thm 1, (1.3) | every response satisfies 0 <= T <= B_f(Pi) for one Pi in M (discrete analogue, computed by minimisation) | s3_bound_discrete_cells |
| 11 | Sec 1.1, after Thm 1 | the test is an SDP in the fourth moments: 5 numbers in the plane, 15 in space | s1_moment_counts |
| 12 | Sec 1.1, What was known | a single applied strain is covered in the plane when det <= 0 and in space when indefinite with zero determinant; these are the wall jumps a (.) n, and a dilation is not one | s1_dilation_not_a_jump |
| 13 | Sec 1.1, A nearly void or nearly rigid phase | the limits as delta -> 0 of the responses T_delta are the tensors of G_f (proved in Sec 6.4) | s6_nearly |
| 14 | Sec 1.2, before Thm 3 | an isotropic stiffness has eigenvalue d kappa_* on I and 2mu_* on trace-free matrices; with a rigid phase the compliance has 1/(d kappa_*) and 1/(2mu_*) | s1_C_eigenvalues, s1_rect_direct_C_Id, s8_rect_ends_direct |
| 15 | Sec 1.2, before Thm 3 | b = 2(d-1)mu/d; s = kappa mu/(kappa+2mu) (d = 2), mu(9kappa+8mu)/(6(kappa+2mu)) (d = 3) | s8_p_r_exact, s8_rect_hashin_shtrikman |
| 16 | Sec 1.2, Thm 3 | K_f = f kappa b/(b+(1-f)kappa), M_f = f mu s/(s+(1-f)mu), K^f = (kappa+(1-f)b)/f, M^f = (mu+(1-f)s)/f | s8_rect_ends_exact, s8_rect_ends_direct, s8_rect_hashin_shtrikman |
| 17 | Sec 1.2, after Thm 3 | the four finite ends are the Hashin-Shtrikman bounds in space and the bounds of Hill and Hashin in the plane, at a void or rigid second phase | s8_rect_hashin_shtrikman |
| 18 | Sec 1.2, after Thm 3 | C = Id in space is (kappa, mu) = (1/3, 1/2) | s1_C_eigenvalues |
| 19 | Sec 1.2, after Thm 3; Figure 9 | at f = 1/2 the rectangles are [0,2/15] x [0,7/44] and [4/3,inf] x [23/16,inf] | s1_rect_exact_C_Id (exact), s1_rect_direct_C_Id (from projections) |
| 20 | Sec 1.3, Thm 4(a) | 0 <= kappa_* <= f kappa, 0 <= mu_* <= f mu; mu_* - c kappa_* < mu | s2_dual_tests (A <= fD), s8_p9 |
| 21 | Sec 1.3, Thm 4(b),(c) | every (K, M) in [0,kappa) x (0,mu) occurs; sup mu_* - c kappa_* = mu | s8_p9 |
| 22 | Sec 1.3, after Thm 4 | the Poisson ratio is exactly -1 at K = 0 | s1_poisson |
| 23 | Sec 1.3, after Thm 4 | in the frame of Section 4 a collar moves further than the blocks separate by a factor of order 1/eta (sqrt2/eta in the plane, sqrt3/eta and sqrt14/eta in space), across a gap of a thousandth of a tile in the plane and of a millionth in space | s1_collar_travel |
| 24 | Sec 1.4, Thm 5(a) | isotropic limits of Q_inf: 0 <= kappa_* <= f mu/(1-f), 0 <= mu_* <= f mu/(2-f) | s8_p11, s8_Phi, s8_translation_discrete |
| 25 | Sec 1.4, Thm 5(b) | one sheet of fraction 19/20 has kappa_* = 0 and mu_* = 9mu/10 | s8_p11, s1_p11_numbers |
| 26 | Sec 1.4, Thm 5(c) | supremum mu over sheets with kappa_* = 0, not attained | s8_p11 |
| 27 | Sec 1.4, after Thm 5; Figure 1 | f/(2-f) passes 4/5 at f = 8/9 | s1_p11_numbers |
| 28 | Sec 1.4, after Thm 5; Figure 1 | f/(2-f) passes 0.8528 at f ~ 0.9206 | s1_p11_numbers |
| 29 | Sec 1.5, How the proof goes | a wall of sliding material releases only strains a (.) n, the jump across a wall of normal n; a dilation is not of this form | s1_dilation_not_a_jump |
| 30 | Sec 2.1 | the Fourier coefficient of e(w) at k is i w^(k) (.) k | s2_fourier_strain |
| 31 | Sec 2.1 | \|a (.) n\|^2 = (\|a\|^2 + (a.n)^2)/2 >= \|a\|^2/2 | s2_sym_norm |
| 32 | Sec 2.1 | mean-zero compatible strains and equilibrated stresses are orthogonal complements among mean-zero fields | s2_work_identity |
| 33 | Sec 2.1, (2.1) | <z:y> = <z>:<y> | s2_work_identity |
| 34 | Sec 2.1, Lemma 7 (i) | the response is a quadratic form with 0 <= A <= fD | s2_dual_tests |
| 35 | Sec 2.1, Lemma 7 (ii) | y_F = chi D p_F is a dual field with <y_F> = AF and <y_F:D^{-1}y_F> = F:AF | s2_dual_tests |
| 36 | Sec 2.1, Lemma 7 (iii), (2.2) | F:AF >= 2F:H - <y:D^{-1}y> for every dual field of mean H | s2_dual_tests |
| 37 | Sec 2.1, Lemma 7 (iv) | means of dual fields lie in ran A; least cost of mean H is H:A^dagger H (also for singular A) | s2_dual_tests |
| 38 | Sec 2.2 | (L Psi)_ij = sum d_k d_l Psi_ikjl is symmetric and divergence free | s2_potential_L |
| 39 | Sec 2.2 | in the plane Psi has one component and L Psi is the Airy stress | s2_potential_L, s2_airy |
| 40 | Sec 2.2, Lemma 8 (i) | Fourier formula for Psi^(xi): symmetries; contraction with -xi_k xi_l returns tau^; \|xi\|^2\|Psi^\| <= 4\|tau^\| | s2_potential_fourier |
| 41 | Sec 2.2, Lemma 8 (ii) | Psi^H = (x_k x_l H_ij - x_i x_l H_kj - x_k x_j H_il + x_i x_j H_kl)/(d(d-1)) gives L Psi^H = H; terms contribute d(d+1), -(d+1), -(d+1), 2 | s2_potential_quadratic |
| 42 | Sec 2.2, Lemma 8 (iii) | H + L(zeta Psi) is equilibrated (L of anything with the symmetries is) | s2_potential_L |
| 43 | Sec 3.1, Lemma 9 proof | <(1-eta)\|Z+g\|^2> = \|Z\|^2 + \|\|g\|\|^2 + 2 phi p:Z + phi\|p\|^2 + 2<eta p:g> - <eta\|Z+g+p\|^2> | s3_bound_expansion |
| 44 | Sec 3.1, Lemma 9 proof | sum over k != 0 of \|eta^(k)\|^2 = <eta^2> - <eta>^2 = f phi; the weights of Pi sum to one | s3_parseval_indicator |
| 45 | Sec 3.1, Lemma 9 proof | minimum over p at p = -(phi Id + f Pi)^{-1} Z with value Z:[Id - phi(phi Id + f Pi)^{-1}]Z = F:B_f(Pi)F | s3_bound_minimum |
| 46 | Sec 3.1, Lemma 9 | T <= B_f(Pi) with Pi = sum \|eta^(k)\|^2 Pi_{k/\|k\|}/(f(1-f)) (exact discrete analogue, void and rigid, d = 2, 3) | s3_bound_discrete_cells |
| 47 | Sec 3.1, Lemma 10 (i), (3.1) | the block matrix is PSD iff T <= B_f(Pi); Schur complement Id - D^{-1/2}TD^{-1/2} - (1-f)((1-f)Id + f Pi)^{-1} | s3_schur_lmi |
| 48 | Sec 3.1, after Lemma 10 | the block (3.1) alone admits T = -D | s3_schur_lmi |
| 49 | Sec 3.1, Lemma 10 (ii) | D^{-1/2}B_f(Pi)D^{-1/2} = Pi(Pi + q Id)^{-1}; B_f(Pi) <= fD; B_f(Pi) > 0 iff Pi > 0 | s3_testset_ii |
| 50 | Sec 3.1, Lemma 10 (iii) | Pi_0 > 0; x.(a(.)n)x = (a.x)(n.x); the J_n, and the N_n, have zero intersection | s3_testset_iii |
| 51 | Sec 3.2 | kappa + b = lambda + 2mu, lambda = kappa - 2mu/d | s3_lame |
| 52 | Sec 3.2, Prop 11 proof | l^T Z = Zn; l^T C l = mu I + (kappa + b - mu) n n^T | s3_acoustic_tensor |
| 53 | Sec 3.2, Prop 11 | G:P(n^4)G = tr(Z^2 N)/mu - (1/mu - 1/(kappa+b)) Z:WZ is the projection onto C^{1/2}J_n (against QR, d = 2, 3) | s3_moments_projection |
| 54 | Sec 3.2, Prop 11 proof | void: Pi_n = Id - P(n^4); rigid: (C^{-1/2}N_n)^perp = C^{1/2}J_n, Pi_n = P(n^4) | s3_moments_projection |
| 55 | Sec 3.2, Prop 11 | M = {Id - P(W)} (void), {P(W)} (rigid): averages of Pi_n are P of the fourth moment | s3_moments_measure |
| 56 | Sec 3.2, Prop 11 proof | W = conv{n^4}: W in the set W (double trace one, Z:WZ >= 0) is a mixture of fourth powers | s3_moments_hull (numerical, interior W) |
| 57 | Sec 3.2, Example 12 | C = Id is kappa = mu = 1/2; h, d_1, d_2 orthonormal; Pi_n projects onto t(x)t, coordinates (1, cos 2a, sin 2a)/sqrt2; B_{1/2}(Pi) = Pi(Id+Pi)^{-1} | s3_mislead_setup |
| 58 | Sec 3.2, Example 12 | every moment has entry 1/2 on h and trace 1/2 on the two shears | s3_mislead_setup, s3_mislead_region |
| 59 | Sec 3.2, Example 12 | for T = diag(1/3, x, y) the test reads Pi >= T(Id-T)^{-1}, feasible iff x/(1-x) + y/(1-y) <= 1/2 | s3_mislead_region |
| 60 | Sec 3.2, Example 12 | tangents at 0, 90 deg with the weight w_1/2 each and at +-45 deg with the weight w_2/2 each, w_1 + w_2 = 1, give Pi = diag(1/2, w_1/2, w_2/2) | s3_mislead_region |
| 61 | Sec 3.2, Example 12; Figure 3 | diag(1/3,1/4,1/7) is on the boundary of G_{1/2}; diag(1/3,1/4,1/5) is outside | s3_mislead_points |
| 62 | Sec 3.2, Example 12 | two principal tangents of E, equally weighted, give E:BE = \|E\|^2/3 >= E:TE, so cB in G_{1/2} matches each single load | s3_mislead_single_loads |
| 63 | Sec 3.3, Lemma 13 proof | F + e(l zeta w(x/l)) and H + L(l^2 zeta Psi(x/l)) rescale the cell fields | s3_cube_scaling |
| 64 | Sec 3.3, (3.2) | the quadratic part in j is t(1-t) j:((1-t)A + tB)j; U = B at t = 0, U = A at t = 1 | s3_layer_fields |
| 65 | Sec 3.3, Lemma 14 proof | two-slab fields: mean F, jump j in L_n, y1 - y2 orthogonal to L_n; the derivative of (3.2) in F is 2(t y1 + (1-t) y2), so the mean is UF; <z:y> = t z1:Az1 + (1-t) z2:Bz2 = F:UF | s3_layer_fields |
| 66 | Sec 3.3, Lemma 15 proof | at every step X >= 0 and H = Id - X > 0; j = K^{-1}PHF, K = P(t Id + (1-t)X)P = P - (1-t)PHP | s3_upper_recursion, s3_upper_identities |
| 67 | Sec 3.3, Lemma 15 proof | Id - X' = t[H + (1-t)HPK^{-1}PH] and t(Id - X')^{-1} = H^{-1} - (1-t)P | s3_upper_identities |
| 68 | Sec 3.3, Lemma 15 proof | v_i = 1 - f sum_{j<=i} w_j, t_i = v_i/v_{i-1}: (1-f)(Id - X_m)^{-1} = (1-f)Id + f Pi, X_m = Id - q(Pi+q Id)^{-1}, prod t_i = 1-f; iterating (3.2) from X_0 = 0 ends at B_f(Pi) | s3_upper_recursion |
| 69 | Sec 4, Lemma 16 | 1 - L <= 1/N | s4_planar_geometry |
| 70 | Sec 4.1, (4.1), (4.2) | the psi' terms of grad u are skew; e(u) = -psi''(r)(du.xi)/(g^2\|b\|^4) b(x)b | s4_bend_strain |
| 71 | Sec 4.1, (4.2) | \|e(u)\| <= c\|du\|rho/g^2 (c = sup\|psi''\|) | s4_bend_ends |
| 72 | Sec 4.1, after (4.2) | u = U_0 near z = 0 (\|r\| <= rho/g < 1/4) and U_0 + du near z = g (r > 3/4) | s4_bend_ends |
| 73 | Sec 4.1, bundles | (q/A) b(x)b has no traction on the sides and passes q b through every section since b.n = 1 | s4_bundle_stress |
| 74 | Sec 4.2, Geometry | gamma_0 = 1/1000, h = 1/(N+gamma_0), L = Nh, g = gamma_0 h/3, 1-L = 3g | s4_planar_geometry |
| 75 | Sec 4.2, Geometry | 2N patches \|y - y_r\| <= p/2, y_r = (2r-1)h/4, p = h/24, eps_r = (-1)^{r+1} | s4_planar_geometry |
| 76 | Sec 4.2, Geometry; Figure 4 | collars g < z < 2g, \|y - y_r\| < 2p, h/2 apart with half-width 2p = h/12; last rods over the sections where the continuations of the first rods leave the collar; connectors \|z - 3g/2\| <= g/8 from y_r + 2p to y_{r+1} - 2p, longer than g | s4_planar_geometry |
| 77 | Sec 4.2, Geometry | arms \|z - 3g/2\| < g/8, y_{2N} < y < L + 13g/8 overlap in (L+11g/8, L+13g/8)^2 | s4_planar_geometry |
| 78 | Sec 4.2, Geometry | a rod drifts sideways by at most 4g, far less than p (p/(4g) = 125/4) | s4_planar_geometry |
| 79 | Sec 4.2, Geometry | each patch in k even parts, middle half kept: bundle section A = p/2, halves with centroids p/2 apart | s4_planar_geometry |
| 80 | Sec 4.2, The strain F | du.m_eps = 0, du.l_eps = s_i - ((eps + eta s_i) - eps)/eta = 0, du.t = 0; corner body has the one translation FR + (e_1+e_2)/eta | s4_planar_orthogonality |
| 81 | Sec 4.2, A stress H | q_{i eps} = (alpha_i + eps(beta_i - eta s_i alpha_i))/2 gives q_{i+} l_+ + q_{i-} l_- = He_i | s4_planar_loads |
| 82 | Sec 4.2, A stress H | collar r receives (q_{i eps}/N)(l_eps - m_eps) = delta_r t, delta_r = eta s_i q_{i eps_r}/N | s4_planar_loads |
| 83 | Sec 4.2, A stress H | connector loads -(delta_1 + ... + delta_r) balance collars 1..2N-1; the last collar gets eta s_i alpha_i t | s4_planar_loads |
| 84 | Sec 4.2, A stress H | corner body receives eta(s_1 alpha_1 e_2 + s_2 alpha_2 e_1) = eta s_1 alpha_1(e_2 - e_1) since H:F = 0; m_- = e_1 - e_2; lowering by eta s_1 alpha_1 balances | s4_planar_loads |
| 85 | Sec 4.2, A stress H | a couple +a, -a on the two halves has moment a(p/2) t ^ m_eps != 0 and cancels each body's moment; \|a\| ~ eta\|H\| | s4_planar_balance |
| 86 | Sec 4.3, The block | the rods exert zero total force and moment on the block: the last bundles of face i pull the next block with -He_i, moved to the side x_i = 0; sum_i e_i ^ He_i = 0 for symmetric H | s4_planar_balance, s4_block_moment |
| 87 | Sec 4.3, The block | first bundles of a tile pass (He_i - eta s_i alpha_i t)/N; last bundles pass He_i/N^{d-1}, the force of L^{1-d}H on a tile | s4_planar_loads, s4_planar_balance, s4_planar_geometry |
| 88 | Sec 4.3, The block | int_S \|v - v_S\|^2 = (1/(2\|S\|)) iint \|v(x)-v(y)\|^2 <= c h iint \|v(x)-v(y)\|^2/\|x-y\|^d | s4_tile_identity |
| 89 | Sec 4.3, The assembly | a section L + 2g < x_i < 1 meets only last rods, which pass He_i, so <tau_H> = H; (L^{1-d} - 1) and the volume outside the block are O(h) | s4_planar_geometry, s4_planar_balance |
| 90 | Sec 4.4, Directions | w_1 = (1,1,1), w_2 = (1,2,3); m.n = l.n = 1, m.w_a = 0, l.w_a = eta s_i; m_{ia0}, m_{ia1} span w_a^perp; pi_{i1}, pi_{i2} independent so t_{i1}, t_{i2} span n^perp | s4_space_directions |
| 91 | Sec 4.4, The strain F | du = w_a/eta orthogonal to m_iar; du = s_i n - w_a/eta orthogonal to l_iar | s4_space_directions |
| 92 | Sec 4.4, Geometry | gamma_0 = 10^-6, p = h/400, centres (jh/5, h/2), k even, A = p^2/4, drift < p/100, guards of side 8p disjoint since the patches are 80p apart | s4_space_geometry |
| 93 | Sec 4.4, Geometry; Figure 5 | g_1 = 7g/6, g_2 = 10g/6: slabs of thickness g/6 in the middle third, apart, ending below 2g; collars stay inside their guards | s4_space_geometry |
| 94 | Sec 4.4, What meets what | the slab over x_i = L is L+g_a < x_i < L+g_a+g/6, p < x_j < L+g_a+g/6; the two shells are disjoint (largest coordinate in (L+7g/6, L+8g/6) and (L+10g/6, L+11g/6)) | s4_space_what_meets_what |
| 95 | Sec 4.4, What meets what | rods and collars of different patches are apart: each lies within p of the centre of its patch, the centres are 80p apart, and over different faces x_i = L and x_j = L the first have x_j < L and the second x_j >= L | s4_space_what_meets_what |
| 96 | Sec 4.4, What meets what | a collar lies within p of its centre at g < z < 2g, meets the slab of its own label in an open set, stays 3p from the slab of the other label, and has x_j < L on the other faces | s4_space_what_meets_what (all patches, all faces, both labels, N = 1, 2, 3) |
| 97 | Sec 4.4, What meets what | rods lie at 0 < z < g and 2g < z < 3g with the other coordinates in (p, L), the patches being at least h/5 - p from the edges of their tiles; so they meet no shell | s4_space_what_meets_what, s4_space_geometry |
| 98 | Sec 4.4, What meets what | a frame lies outside the block; the block, rods and frames of the period displaced by R lie in the closed cube R + [0,1]^3, and the frames of the period in (p, L+2g)^3, at a positive distance from its boundary | s4_space_what_meets_what |
| 99 | Sec 4.4, What meets what | a slab minus the closed guards is a union of open boxes with a connected overlap graph; the guards of the other faces do not reach it; the three slabs overlap; each collar overlaps its slab | s4_space_what_meets_what |
| 100 | Sec 4.4, A stress H | loads q_iar exist, linear in H, with q_{ia0}+q_{ia1} = n.Hn/2 and sum q l = Hn | s4_space_loads |
| 101 | Sec 4.4, A stress H | f_a = eta sum_i s_i(q_{ia0}+q_{ia1})v_ia = (eta/2) sum_i s_i H_ii v_ia; w_a.v_ia = 1; w_a.f_a = (eta/2)F:H; f_a in span(m_{1a0}, m_{1a1}) | s4_space_loads |
| 102 | Sec 4.4, A stress H | the couples a_rj (p/2) e_j ^ m_{1ar} (j = 2, 3; r = 0, 1) span all bivectors; e_1^perp and w_a^perp distinct | s4_space_couples |
| 103 | Sec 4.3, The block (space) | first bundles pass He_i/N^2 up to c eta\|H\|/N^2 | s4_space_loads |
| 104 | Sec 4.5, fibres; Figure 6 | K_0 = [1/8,7/8]; K_j: 2^j equal intervals, \|K_j\| = 1/2 + 2^{-j-2}, intervals shorter than 2^{-j}; K symmetric of length 1/2, without interior points (so a bundle of fibres has a boundary of positive volume, Sec 9.2) | s4_fibres_K |
| 105 | Sec 4.5, Lemma 17 proof | the fibre section of a bundle and of each half has the same measure and centroid as before | s4_fibres_K |
| 106 | Sec 5.1, A link; Figure 7 | Q_ij is a square with one vertex on each side of its box; neighbours share it; squares touch at corners only; all within 2h of the axis | s5_squares |
| 107 | Sec 5.1, A link | the arm of half-width h/16 from a hub to the centre of its end square overlaps that square and no other; the hub square of side h meets its arm and no square of the link | s5_arm |
| 108 | Sec 5.1, Contacts | variation 2 delta on a circle gives int \|grad u\|^2 >= 2 delta^2/(pi rho), divergent in rho | s5_contact_energy |
| 109 | Sec 5.1, The link as one equation | contacts at (1/2, s th), (1+s th, 1/2), (1/2, 1-s th), (-s th, 1/2); sides d_1, d_2, -d_1, -d_2, independent; (w_2-w_4)Jd_1 + (w_3-w_1)Jd_2 = 0 | s5_contact_cycle |
| 110 | Sec 5.1, (5.1) | v(x+hd) - v(x) = h(wbar J - 2 theta varpi Id)d for d = t, n | s5_centre_velocities |
| 111 | Sec 5.1, link | welded squares have sigma = 1; Ha - 2 nu h w Jt = (k-2nu)h((w-varpi)Jt - 2 theta varpi t), i.e. Ht - wn = -(1-2nu/k)varpi(n + 2 theta t) | s5_link_sum |
| 112 | Sec 5.1, (5.2) | n.Ht - beta t.Ht = w, beta = 1/(2 theta), \|beta\| > 1; a link admits H with spin w exactly then | s5_link_sum, s5_link_solver (all contacts solved) |
| 113 | Sec 5.1, Two links | t_2 is t_1 turned anticlockwise, t_2 = c t_1 + s J t_1; Jt_1 = (t_2 - c t_1)/s, Jt_2 = (c t_2 - t_1)/s; difference of the left sides = e:H/(s g_12) for beta_1 = -(c + g_11/g_12)/s, beta_2 = (c + g_22/g_12)/s (and not with t_2 turned clockwise) | s5_two_links |
| 114 | Sec 5.1, Two links | with these betas two links on a common hub admit H exactly when e:H = 0 | s5_two_links (all contacts solved) |
| 115 | Sec 5.1, Two links | rank two: t_2 = sin(phi) t_1 + cos(phi) J t_1, vartheta = pi/2 - phi, g_12 small and not zero, g_11, g_22 near the eigenvalues, \|beta\| large; rank one: t_1, t_2 at -vartheta/2, vartheta/2 from v anticlockwise, all g equal, \|beta\| = (1+c)/s > 1 | s5_two_links |
| 116 | Sec 5.1, Two links | the hub is the square of side h, the larger mesh, with four arms; with nu chosen in terms of \|a_1\|/\|a_2\| and vartheta the pieces meet only at the corner contacts and the welds, and pieces that do not touch are at least c h apart | s5_framework (four geometries, k and 2k) |
| 117 | Sec 5.1, The small correction | (wbar J - 2 theta varpi Id - H)t = -(2nu/k) varpi(n + 2 theta t); squares within 2h of the axis; bisectors at a contact make an obtuse angle | s5_link_correction, s5_squares |
| 118 | Sec 5.2; Figure 8 | a bar with point contacts allows end velocities v_1, v_2 iff v_2 - v_1 is orthogonal to it; ends of bar i differ by (H - Omega)q_i + Omega d_i' | s5_bar_condition |
| 119 | Sec 5.2, Four equations | u_1, v independent with u_1.ev != 0, u_3 outside their plane, u_2 = u_3 + v give a basis with u_1.e(u_2 - u_3) != 0; e = sum g_ij b_i b_j^T with g_ij = u_i.e u_j | s5_four_bars |
| 120 | Sec 5.2, (5.3) | sum d_i q_i^T = e; det(q_i x d_i, i <= 3) = nonzero multiple (det(b)^2) of lambda(g_23 - lambda)(g_12 - g_13) | s5_four_bars |
| 121 | Sec 5.2, Four equations | (d_i (x) q_i):H = varpi.(q_i x d_i); sum q_i x d_i = 0; solvable iff e:H = 0, uniquely | s5_four_bars, s5_bar_condition |
| 122 | Sec 5.2, Contacts | g(s) = 2(r - sqrt(r^2 - s^2)) of order s^2/r; int delta^2/(4g) 2 pi s ds diverges | s5_cap_gap |
| 123 | Sec 5.2, The small correction | axial derivative <= c\|H\| s/g(s) <= c\|H\| r_0/s, squared gradient integrable; int \|grad zeta_r\|^2 <= c/\|log r\| | s5_cap_gap |
| 124 | Sec 6.1, (6.1) | A_e = A - (Ae)(x)(Ae)/(e:Ae); F:A_eF = min_s (F+se):A(F+se) = max_{H perp e}(2F:H - H:A^{-1}H) | s6_release_formula |
| 125 | Sec 6.1 | A_e is the largest PSD tensor below A annihilating e | s6_release_formula |
| 126 | Sec 6.2, Prop 20 proof | an n with e not in L_n exists; A, A_e positive definite on L_n; (3.2) monotone, L_n^t(X,X) = X; the laminates L_n^t(A, A_e) cover the segment from A_e to A | s6_laminate_segment, s3_testset_iii |
| 127 | Sec 6.2, (6.2) | (A^{-1} + beta e(x)e)^{-1} = A - beta/(1 + beta e:Ae)(Ae)(x)(Ae), 0 <= beta <= inf | s6_rank_one_update |
| 128 | Sec 6.2, Prop 20 proof | T^{-1} - B^{-1} = sum beta_nu e_nu (x) e_nu, added one at a time by (6.2), reaches T | s6_rank_one_path |
| 129 | Sec 6.2, (6.3) | 0 < T_eps = (1-eps)T + (eps/2)B_0 < B_f((1-eps)Pi + eps Pi_0) (convexity of K_f) | s6_strict_interior |
| 130 | Sec 6.3, proof of Thm 1 | cubes of fraction g in a share (1-f)/(1-g): solid fraction exactly f; added share 1 - (1-f)/(1-g) <= c delta | s6_exact_fraction |
| 131 | Sec 6.3, proof of Thm 1 | f = 1 gives D and f = 0 gives 0 | s6_endpoints |
| 132 | Sec 6.4 | for a fixed cell the form F:T_delta F decreases as delta decreases, and its infimum over delta > 0 is F:TF: T_delta -> T | s6_nearly (discrete cells, T_delta by direct minimisation) |
| 133 | Sec 6.4 | with p = -(phi Id + f Pi)^{-1}Z and g = -P_F(eta p): \|p\| <= \|Z\|/phi, \|\|g\|\|^2 <= phi\|p\|^2, <\|Z+g\|^2> = \|Z\|^2 + \|\|g\|\|^2 <= (1+1/phi)\|Z\|^2; the field z = D^{-1/2}(Z+g) reaches the bound | s6_nearly |
| 134 | Sec 6.4 | T_delta <= B_f(Pi) + c delta D, c depending only on f, D and D_0; the printed steps give c = (1+1/phi) lambda_max(D^{-1/2}D_0D^{-1/2}) | s6_nearly |
| 135 | Sec 7, opening; Step 3, (7.1) | arithmetic and harmonic means of nearby tensors agree to first order: both are T_R + (delta/r) sum x_j b_j up to c delta^2; fraction likewise | s7_means |
| 136 | Sec 7, Step 3 | each cube of the room in the same number of cubes, a multiple of r: rM cubes, M > delta^{-2}; cube counts m, M-m-1 and one in transition; transition cubes of total volume <= 1/M < delta^2 | s7_transition |
| 137 | Sec 7, Step 4 | P Psi_s(x) = (P Psi)(x/s) for Psi_s = s^k Psi(x/s) | s3_cube_scaling |
| 138 | Sec 8.1, proof of Thm 3 | rotations act by E -> rho E rho^T, commute with D, send Pi_n to Pi_{rho n}; Pi_0 is self-adjoint and commutes with rotations, so it is a multiple of the identity on I and on the trace-free matrices | s8_rotation, s8_isotropic_moment |
| 139 | Sec 8.1, proof of Thm 3 | P_0 = P(W_0) for the average W_0 of n^4 over the sphere, which has N = I/d | s8_isotropic_moment |
| 140 | Sec 8.1, proof of Thm 3 | p = kappa/mu - (1/mu - 1/(kappa+b))kappa = kappa/(kappa+b); r = (d - p)/(d(d+1)/2 - 1); each projection has trace d | s8_p_r_exact, s8_p_r_direct |
| 141 | Sec 8.1, proof of Thm 3 | b = kappa(1/p - 1), s = mu(1/r - 1) | s8_p_r_exact |
| 142 | Sec 8.1, proof of Thm 3 | void: d kappa f(1-p)/(1-fp) = d K_f, 2mu f(1-r)/(1-fr) = 2M_f; rigid: (1/(d kappa)) fp/(1-f+fp) = 1/(d K^f), (1/(2mu)) fr/(1-f+fr) = 1/(2M^f) | s8_rect_ends_exact, s8_rect_ends_direct |
| 143 | Sec 8.2, proof of Thm 4 | K_f <= f kappa, M_f <= f mu, K_f -> kappa, M_f -> mu as f -> 1 (increasing) | s8_p9 |
| 144 | Sec 8.3, Lemma 21 proof | the right side chi psi - (1-f)^{-1}<chi psi>(1-chi) has mean zero | s8_small_identities |
| 145 | Sec 8.3, Lemma 21 | Q_inf(F) = max over equilibrated tau vanishing outside S of 2F:<tau> - <\|dev tau\|^2>/(2mu) | s8_translation_discrete |
| 146 | Sec 8.3, (8.1) | <det tau> = det <tau> for equilibrated planar tau | s8_det_null_lagrangian |
| 147 | Sec 8.3 | det tau = (tr tau)^2/4 - \|dev tau\|^2/2 | s8_det_formula |
| 148 | Sec 8.3, (8.2) | \|dev tau\|^2/(2mu) = (tr tau)^2/(4kappa') + \|dev tau\|^2/(2mu') - det tau/kappa' with 1/mu = 1/mu' + 1/kappa'; companion (2mu, 2mu) | s8_det_formula |
| 149 | Sec 8.3, Lemma 22 | Q_inf(F) = F:Phi(T')F, Phi(X) = X^{1/2}(Id - X^{1/2} Delta X^{1/2})^{-1} X^{1/2} | s8_translation_discrete |
| 150 | Sec 8.3, Lemma 22 proof | C'^{-1} - Delta is the incompressible compliance; X <= fC' gives Id - X^{1/2}Delta X^{1/2} >= (1-f)Id; H:X^dagger H - H:Delta H >= (1-f)H:X^dagger H on ran X, and F:Phi(X)F is its Legendre transform at 2F; Phi injective, commutes with rotations | s8_Phi |
| 151 | Sec 8.3, Lemma 22 | Delta has eigenvalues 1/(2kappa') on I and -1/(2kappa') on trace-free; 1/K = 1/K' - 1/kappa', 1/M = 1/M' + 1/kappa' | s8_Phi |
| 152 | Sec 8.3, proof of Thm 5 | kappa' = mu' = b' = 2mu, s' = 2mu/3; K'_f = 2f mu/(2-f), M'_f = 2f mu/(4-3f) | s8_p11 |
| 153 | Sec 8.3, proof of Thm 5 | ((2-f)/(2f mu) - 1/(2mu))^{-1} = f mu/(1-f); ((4-3f)/(2f mu) + 1/(2mu))^{-1} = f mu/(2-f); the maps are increasing | s8_p11 |
| 154 | Sec 8.3, proof of Thm 5 | f = 19/20, K = 0, M = 9mu/10 admissible because 9/10 < 19/21 (equivalently M' = 18mu/11 < M'_f = 38mu/23) | s8_p11 |
| 155 | Sec 8.3, proof of Thm 5 (c) | f mu/(2-f) < mu for f < 1, tending to mu; also the kappa -> infinity limit of the planar K_f, M_f | s8_p11 |
| 156 | Sec 8.4, proof of Prop 6 | x -> r(x - lambda) + lambda differs from r by lambda - Omega lambda; lambda.Omega lambda = 0 for skew Omega, so Omega lambda - lambda -> 0 forces lambda = 0 | s8_small_identities |
| 157 | Sec 9.1 | isotropic D with kappa and mu: D self-adjoint with F:DF = 2mu\|F\|^2 + (kappa - 2mu/d)(tr F)^2 | s9_lean_isotropic |
| 158 | Sec 9.2, Milton.P14.Extreme | interval ends d f kappa b/(b+(1-f)kappa), 2 f mu s/(s+(1-f)mu), f/(d(kappa+(1-f)b)), f/(2(mu+(1-f)s)); f = 0 and f = 1 ends | s9_lean_P14 |
| 159 | Sec 9.2, Milton.P10.Answer | m - p k < mu for every cell | s8_p9 |
| 160 | Sec 9.2, Milton.P11.Answer | a sheet with kappa_* = 0 and mu_* > 4mu/5; Thm 5 contains it (9mu/10 > 4mu/5) | s8_p11, s1_p11_numbers |
| 161 | Sec 9.2, short | short A e = A - (1/(e:Ae)) (Ae)(x)(Ae) is A_e of (6.1) for \|e\| = 1 | s6_release_formula |

## Printed but not recomputed

| Where | What | Why |
|---|---|---|
| Abstract, Sec 1.4 | Milton's 4mu/5 in a limit of laminates | Milton's result, cited. The paper's numbers are compared with it (s1_p11_numbers) |
| Abstract, Sec 1.4 | Chen's 0.8528 | Chen's result, cited. The paper's numbers are compared with it (s1_p11_numbers) |
| Sec 1.1, What was known | what Theorems 10.1 and 10.2 of Milton, Briane and Harutyunyan cover | a statement about another paper. Its algebraic core is checked: the wall jumps a (.) n are the strains with det <= 0 in the plane and the indefinite ones of zero determinant in space (s1_dilation_not_a_jump) |
| Sec 1.1, Sec 1.2, Sec 1.5 | what Milton, Serkov and Movchan, Milton and Camar-Eddine, Sigmund, Chen (more than 0.8528 of the shear modulus at free dilation), and Ostanin, Ovchinnikov, Tozoni and Zorin found; that at a void or rigid phase the bounds of Cherkaev and Gibiansky and of Berryman and Milton say no more than those of Hashin and Shtrikman | statements about other papers |
| Sec 9 | what the formal proof builds | a statement about the Lean proof, with no number in it |
| Sec 4.1 (4.3), (4.4), Sec 4.2 (4.5), Sec 4.3 | Korn and trace bounds, the choice of eta, the bound c h \|H\|^2 | the constants c, c_P, c_N have no printed value. What they rest on is checked: 1 - L, the terms of order h, the tile forces |
| Sec 4.4 | that the forces of the first and the last bundle at a collar act along lines through one point | no number is printed. The points of action and the sections are the ones the geometry checks use |
| Sec 5.1 | the Lipschitz extension and its constant | no number is printed. The choice of nu and the distance c h are checked on four geometries (s5_framework) |
| Sec 6, Sec 7 Steps 4 and 5, Lemma 17, Prop 6 | limits, Brouwer, Poincare, the topology of Lipschitz solids | arguments with no printed number. Their identities are covered above |
| Sec 9 | the Lean proofs | not rerun here. The formulas printed in Milton.P14.Extreme and short are checked (s9_lean_P14, s6_release_formula) |
