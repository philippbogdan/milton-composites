# From each printed number to its check

Produced by checks/check.py (run checks/run.sh). One row per number or formula printed in paper.tex.

| id | where in the paper | what is printed | result | how it is checked |
|---|---|---|---|---|
| T1.F | Theorem 1 | F = K_f(u,z) I for the six-stage laminate, all f, u, z | pass | symbolic, formula (2) applied six times |
| T1.A | Theorem 1, proof | entries of A | pass | symbolic |
| T1.B | Theorem 1, proof | entries of B | pass | symbolic |
| T1.C | Theorem 1, proof | entries of C, and c | pass | symbolic |
| T1.D | Theorem 1, proof | D = diag(T,T,N), T and N | pass | symbolic |
| T1.E | Theorem 1, proof | E = diag((N+2T)/3,(2N+T)/3,T) | pass | symbolic |
| T1.mean | Theorem 1, proof | (N+2T)/3 = (3+3(f+u)s+fhs^2)/(3(1+us)) = K_f(u,z) | pass | symbolic |
| T1.id | Theorem 1, proof | (1+fs)(1+us) - f(1-f)s^2/3 = 1+(f+u)s+fhs^2/3 | pass | symbolic |
| T1.frac | Theorem 1, proof | material 1 fills h, h-u, 2(h-u), f of A, B, C, D | pass | symbolic |
| T1.gap | Theorem 1, proof | 2(h-u)-f = 4u-(2-f) | pass | symbolic |
| T1.range | Theorem 1 | the four shares lie in (0,1) exactly for (2-f)/4<u<min((2-f)/3,1-f), f<2/3 | pass | 20000 random (f,u) on the arc |
| T1.shares | Theorem 1 | at f=1/4, u=1/2 the shares are 3/4, 2/3, 1/2, 1/2 (then 1/3, 1/2) | pass | exact |
| T1.law | Theorem 1 | F = (z^2+10z+5)/(8(z+1)) at f=1/4, u=1/2 | pass | symbolic |
| T1.pole | after Theorem 1 | A, B, C carry the pole s=-1/(1-h) on axis 3, D has only s=-1/u | pass | symbolic |
| T1.LB1 | after Theorem 1 | at u=(2-f)/4 the last share of D is 1 and D=C | pass | symbolic |
| T1.LA | after Theorem 1 | at u=(2-f)/3 the share of A is 1 (A=P) | pass | symbolic |
| L2 | Lemma 2 | (a) the forms of Q, (b) the forms of a simple laminate and (c) the form of a laminate of two forms, for each axis, (d) the two laminations that give K_c(u,z) I | pass | symbolic, generic letters |
| T3.SQR | Theorem 3, proof | the two forms each of S, Q and R | pass | symbolic in f, u, l, z |
| T3.M14 | Theorem 3, proof | the forms of M_1, M_2, M_3 and of M_4 before H(l)=0 is used, computed by (2) from the pure materials | pass | symbolic in f, u, l, z |
| T3.H | Theorem 3, proof | H(l) = 0 is eta h w = 2(1-u) l, and eta is the share with eta t + (1-eta)(1+w-k) = k | pass | symbolic |
| T3.M56 | Theorem 3, proof | the forms of M_5 and M_6, with poles (u,u,k) and (u,u,u), and c_6 = f | pass | symbolic in f, u, l, z, from the form of M_4 with (1-u) l |
| T3.poles | Theorem 3, proof | the poles and coefficients that change: u in M_1, k in M_2, u in M_5 and M_6, (1-u)w in M_5 | pass | symbolic |
| T3.order | Theorem 3, proof | w = f+2u-1, t-u = 2-f-4u, u-w = 1-f-u, (2h-1)-w = u-t, w-t+u = 2h-1, H(2h-1) = -(w+2h-1) pi_f(u) | pass | symbolic |
| T3.pi | Theorem 3, proof | pi_f at 1/2, (1-f)/2, 1/2-f/3, (2-f)/4, 1-f is f(f-3/2), f(f+1), f/6, -f(f+2)/8, 2(5f^2-5f+1), and r_0(f) is a root | pass | symbolic |
| T3.num | Theorem 3, abstract, after Corollary 4 | r_0(1/4) = (83 - sqrt 481)/144 is about 0.42409 (0.4241), 7/12 is about 0.5833, at f = 1/2 the ends r_0 and 1 - r_0 are about 0.34664 and 0.65336, roots of 5f^2-5f+1 are (5 -+ sqrt 5)/10 | pass | exact and decimal |
| T3.F | Theorem 3 | for f below (5+sqrt 5)/10 and r_0(f) <= u < min((2-f)/4, 1-f): the range is not empty, the shares lie in (0,1], 0<l<w<u<k<h, the share of Lemma 2(d) lies in [0,1], and the laminate, of at most nine stages, has the tensor K_f(u,z) I | pass | 20000 random (f, u, z), every fiftieth at u = r_0(f), built from the pure materials in floating point: largest relative error 1.8e-14, largest eta 1.000000, most stages 9 |
| C4.range | Corollary 4 | the conditions of Theorem 3 on (1-f, 1-u) are f > (5-sqrt 5)/10 and max((3-f)/4, 1-f) < u <= 1 - r_0(1-f) | pass | symbolic |
| C4.closed | after Corollary 4 | for f below (5+sqrt 5)/10 the stretches of Theorems 1 and 3 with the points (2-f)/4, (2-f)/3 or 1-f of Table 1 fill r_0(f) <= u <= min((2-f)/3, 1-f) | pass | 300 values of f: the pieces abut at (2-f)/4 and end at a point of Table 1 |
| C4.mirror | after Corollary 4, abstract | for f above (5-sqrt 5)/10 the mirrored stretches with points of Table 1 fill max((2-f)/3, 1-f) <= u <= 1 - r_0(1-f), and the interval r_0(f) <= u <= min((2-f)/3, 1-f) contains at most two points of Table 1, each one of (2-f)/4, (2-f)/3, 1-f | pass | 2001 values of f |
| known.y | Table 1 | on the arc the y-transform is h e1 + (2-h) e2, so y=2e2, e1+e2, f2e2+(1-f)2e1 are u=(1-f)/3, (2-f)/3, 1-f | pass | symbolic, with Eqs. (13), (21), (24) of Kern, Miller and Milton |
| known.CC | Table 1 | coated cylinders: u=(1-f)/2 and, exchanged, 1-f/2 | pass | symbolic, with their Eqs. (18), (19) |
| known.LB1 | Table 1 | LB1 sits at u=(2-f)/4 (their Eq. (28)); LB2 at (3-f)/4 by exchange | pass | symbolic |
| arc.pts | Section 1, (1) | (1) gives the coated spheres at u=(1-f)/3 and u=1-f/3, and at u=1-f the mean of the simple laminate | pass | symbolic |
| T1.low | Theorem 1, proof | (2-f)/4 - (1-f)/3 = (2+f)/12 and (2-f)/4 - (1-f)/2 = f/4 are positive, h-u = f+2u-1 | pass | symbolic |
| C2.steps | Corollary 4, proof | 1/z - 1 = -s/z, z - (1-f)s = 1 + fs, z - (1-u)s = 1 + us | pass | symbolic |
| C2.id | Corollary 4 | K_f(u,z) = z K_{1-f}(1-u,1/z) | pass | symbolic |
| C2.range | Corollary 4 | conditions of Theorem 1 on (1-f,1-u) are max((2-f)/3,1-f)<u<(3-f)/4, f>1/3 | pass | symbolic |
| C2.half | after Corollary 4 | at f=1/2 the stretches are (3/8,1/2) and (1/2,5/8) | pass | exact |
| C3.im | after Corollary 5 | Im eps_* = 1 + 1/(8(u^2+(1-u)^2)) on the arc of the example | pass | symbolic |
| C3.top | Corollary 5, abstract | u_0 = 1/2 and eps_* = 1/2 + 5i/4 | pass | exact |
| C3.bound | Corollary 5, proof | the bound is 1 + (3/16)(4/3) = 5/4, and 7/16 < 1/2 < 7/12 = ((2-f)/4,(2-f)/3) at f=1/4 | pass | exact |
| C3.seven | after Corollary 5 | the seven earlier points give at most 81/65, at u=7/16 | pass | exact: 6/5, 21/17, 81/65, 46/37, 6/5, 29/25, 70/61 |
| C3.list | Section 2 | at f=1/4 the known values of u are 1/4, 3/8, 7/16, 7/12, 3/4, 7/8, 11/12 | pass | exact |
| C3.gen | Corollary 5, proof | Im eps_* = gamma + f(1-f)(eps1-eps2)^2 Im Y/\|Y\|^2 for real f; 2 eps1, 2 eps2 at height 2 gamma; the arc Y at height 3 gamma; u_0 | pass | symbolic |
| C3.Y | Corollary 5, proof | on the arc Y = 3(u e1 + (1-u) e2) | pass | symbolic |
| C3.lens | Corollary 5, Figure 3 | the other arcs of the lens stay at or below Im = 6/5 < 5/4 in the example | pass | numerical: max Im on doubly coated spheres 1.200000, 1.200000, on the old arc (8) 1.200000 |
| C3.inside | after Corollary 5 | coated cylinders along e1 (core fraction 131/1000), laminated normal to e1 in the share 351/500 with a simple laminate normal to e3, then made isotropic in three steps: fraction 1/4, Im eps_* is about 1.24648 and exceeds 81/65 | pass | exact rational arithmetic: cylinder fraction 131/1000, share 351/500, Im = 1.2464833 |
| C3.81 | after Corollary 5 | 81/65 is about 1.24615 | pass | exact |
| T4.k | Theorem 6, proof | k = p(1 - rho lambda) = C_n(q,p,rho) | pass | symbolic |
| T4.k7 | Theorem 6, proof, (7) | k = (n-1)a/(1-a) p + rho/(1-a) ((1-a)/q + a/p)^(-1) | pass | symbolic |
| T4.div | Theorem 6, proof | q beta + (k-q)(1 + beta m) = 0 | pass | symbolic |
| T4.U | Theorem 6, proof | in U: k + p lambda rho = p | pass | symbolic |
| T4.K | Theorem 6, proof | in K: k - (n-1) a p lambda = q(1 + a lambda) | pass | symbolic |
| T4.mean | Theorem 6, proof | q + (k-q) A b = C_n(k,q,b), A = q/(q+m(k-q)) | pass | symbolic |
| T4.den | Theorem 6, proof | p - a(p-q) = (1-a)p + aq and q + m(k-q) = (1-m)q + mk | pass | symbolic |
| T4.half | Theorem 6, proof | k lies in every open half-plane through 0 that contains p and q | pass | 20000 random pairs, dimensions and volumes |
| T4.vol | Theorem 6, proof | rho + n a = 1 and rho b = b - f for rho = 1 - f/b | pass | symbolic |
| S3.coat | Section 3, (3) | the coated ball responds like C_n(k,q,theta), every n | pass | symbolic radial solution with n a symbol (x1 \|x\|^-n is harmonic) |
| L6.vol | Lemma 8, proof | -n\|C\| + c(1-\|C\|) = 0 with c = nb/(1-b) gives \|C\| = b | pass | symbolic |
| L6.u | Lemma 8, proof | u = -(1-b)/n v has Laplacian 1-b in O and -b outside | pass | symbolic |
| L7.const | Lemma 9, proof | all inequalities between theta, sigma, eta, kappa, tau; (5), also for r below r_0; W_i >= Q_j, 0; the numbers 4/3, 5/3 and 2 of Step 6 | pass | 200000 random (n, rho, depths, distances); least margin of W_i over the obstacle 3.0e-10 d_i^2 |
| L7.lap | Lemma 9, Step 5 | radial Laplacian of Phi is rho outside the ball and -na inside; derivative of Phi + a r^2/2 is (r - s^n r^(1-n))/n | pass | symbolic |
| L7.min | Lemma 9, Step 5 | min over x of (mu1/2)\|x-x_i\|^2 + (mu2/2)\|x-x_j\|^2 is mu1 mu2 L^2 / (2(mu1+mu2)) | pass | symbolic |
| P8.c0 | Proposition 10, proof | c_0 = (p+q)/(p-q) = (7-i)/8 | pass | exact |
| P8.fourier | Proposition 10, proof | alpha_+ = -(k_+/k_-) v_-  and  v_+ = -(k_+/k_-) alpha_-  at each frequency | pass | symbolic |
| P8.quarter | Proposition 10, proof | Re(B)/7 - Im(B) = \|v_+\|^2/4 for B = c_0\|v_+\|^2 - conj(c_0)\|v_-\|^2 | pass | symbolic |
| P8.disc | Proposition 10, proof | the left side of (8) is (3/7)(25/9 - \|mu - 7i/3\|^2 - \|delta\|^2/6) | pass | symbolic |
| P8.top | Proposition 10 | the disc has centre 7i/3, radius 5/3, top 4i | pass | exact |
| P8.k | Proposition 10, proof | C_2(q,p,15/32) = (-1701+475i)/373 | pass | exact |
| P8.4i | Proposition 10, Figure 1 | C_2(C_2(q,p,15/32),q,8/17) = 4i, and 1 - (1/4)/(8/17) = 15/32 | pass | exact |
| P8.loss | after Proposition 10 | each material alone has loss 1 | pass | exact |
| P8.load | Proposition 10, proof | for e=(1,i): e_+=2, e_-=0, (eps e)_+ = tr eps, (eps e)_- = eps11 - eps22 + 2i eps12 | pass | symbolic |
| T9.lap | Theorem 11, Step 1 | Laplacian of Theta outside the body: (1-b)/2 (2b/(1-b) + 2) = 1 | pass | symbolic |
| T9.bdry | Theorem 11, Step 2 | D^2 Theta = nu x nu gives omega = 4 d^2 Theta = -conj(t)^2 | pass | symbolic |
| T9.jet | Theorem 11, Step 1 | on the boundary D^2 Theta = nu x nu, d1 d2 Theta = -g'/(1+g'^2), and d2 d1^2 Theta = -g''(0) where g'(0)=0 | pass | symbolic |
| T9.9 | Theorem 11, (9) | omega^3 = -conj(t)^6 and omega'^2 = -4 kappa^2 conj(t)^6 | pass | symbolic |
| T9.wind | Theorem 11, Step 2 | omega' = 2 i kappa conj(t)^3 on the boundary, so omega winds twice and omega' three times when conj(t) winds once | pass | symbolic |
| T9.step5 | Theorem 11, Step 5 | (i lambda omega/t)^2 = -lambda^2 omega^2 conj(t)^2 = lambda^2 rho omega^3 when omega = -conj(t)^2/rho | pass | symbolic |
| T9.Pi | Theorem 11, Step 3 | on \|zeta\|=1: Pi(zeta) = zeta^3 prod \|1 - conj(zeta_i) zeta\|^2 | pass | 2000 random cases |
| T9.Xi | Theorem 11, Step 4 | Laplacian of Xi is 1 - 1_K: rho - 1_K + (1-rho) + rho*0 in O, 0 + (1-rho) + rho*1 outside; Hessian 0 in K | pass | symbolic |
| S4.lean | Section 4 | each printed Lean definition (13 of them) is word for word in the frozen statement files | pass | text comparison with the Lean statement files, Milton/Targets and Milton/Defs |
| F3 | Figure 3 | the seven dots, the ends of the vermilion stretch (u = r_0(1/4) and 7/12) and the top are the values of (1) at f=1/4 for the example | pass | fig/arc/record.json against the formula |
| F1 | Figure 1 | outer body of area 8/17, computed inclusion of area 1/4 to within 0.002, w = 0 outside the body, lens 16 times | pass | fig/inclusion/record.json: areas 0.2505 and 0.2492 by two counts (rebuild: fig/inclusion/make.sh) |
| F4 | Figure 4 | the line is the diagonal of the body, out to its boundary point, heights are square roots | pass | fig/inclusion/record.json |
