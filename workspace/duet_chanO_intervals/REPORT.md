# p-frame energy: endpoints, one kernel for a whole interval, uniqueness

All SDP results are double precision with random sampling. Nothing here is certified with intervals. "Proved" means a hand argument or exact algebra.

## 1. Exact weights and energies

Write w1 for the total weight of the first orbit, E* = (AB-C^2)/(A+B-2C), w1 = (B-C)/(A+B-2C).

R^3 (6 icosahedron lines, 10 dodecahedron lines):
A = (1+5*5^(-p/2))/6, B = (1+6*3^(-p)+3*(sqrt5/3)^p)/10, C = (((5+2sqrt5)/15)^(p/2)+((5-2sqrt5)/15)^(p/2))/2

R^7 (63 E7 lines, 28 dual lines):
A = (1+32*2^(-p))/63, B = (1+27*3^(-p))/28, C = (3/7)*3^(-p/2)

R^6 (36 E6 lines, 27 dual lines):
A = (1+20*2^(-p))/36, B = (1+16*4^(-p)+10*2^(-p))/27, C = (4/9)*(3/8)^(p/2)

End-point values, exact:
R^3  p=6: w_I = 5/14, E*=1/7.   p=8: w_I = 5/14, E*=1/9.
     w_I'(6) = -(2655/12544) ln3 + (4545/12544) ln5 - (513 sqrt5/1568) ln((1+sqrt5)/2) = -0.0014282564
     w_I'(8) = -(18045/351232) ln3 + (5505/50176) ln5 - (1215 sqrt5/10976) ln((1+sqrt5)/2) = +0.0010234892
     w_I = 5/14 - 0.00142826(p-6) + 0.00094645(p-6)^2 + ... ;  w_I = 5/14 - 0.00102349(8-p) + 0.00033955(8-p)^2 + ...
     E*  = 1/7 - 0.0206106635(p-6) + ... ;  E* = 1/9 + 0.0120411195(8-p) + ...
R^7  p->4+: w_E7 = 3 ln3/(9 ln3 - 8 ln2) = 0.7590013823, slope -0.0194697434, E*=1/21, E*' = -0.0230054826
     p->6-: w_E7 = 8/11, slope -0.0123270283, E*=5/231, E*' = -(32/7623) ln2 - (1/308) ln3 = -0.0064766318
R^6  p->4+: w_E6 = (19 ln2 - 9 ln3)/(36 ln2 - 18 ln3) = 0.6338567133, slope -0.0236131505, E*=1/16, E*' = -0.0264780429
     p->6-: w_E6 = 3/5, slope -0.0114711468, E*=1/32, E*' = -0.0083571426

Why: at p=6 and p=8 the energy is minimised exactly by projective 3- and 4-designs. The icosahedral group has one invariant harmonic of degree 6 and none of degree 8,
so a single condition fixes 5/14 : 9/14 at both ends. The icosahedron alone is only a projective 2-design: its p=6 energy is 13/75 = 0.17333 > 1/7.
For E7 and E6 both orbits are projective 2-designs, so at p=4 every mixture ties, and the derivative problem picks the weight.
The rational weights printed in the 2019 paper (5/84, 9/140; 8/693, 3/308; 1/60, 2/135) are the right-end values.
Inside the row they are slightly suboptimal: excess energy 4.0e-8 (R^3, p=7), 3.3e-6 (E7, p=5), 3.4e-6 (E6, p=5).

## 2. The uniform formulation

With q=p-a, r=a+2-p:  |t|^p = (r/2)|t|^a + (q/2)|t|^(a+2) + q r G_p(t).
The first two terms have an exact two-point certificate K0_p with positive coefficients on degrees 2..a (degree a+2 with coefficient ~q).
So one needs Kt_p with Kt_p + K0_p/(qr) PSD and  avg G_p - Et(p) - sum_cyc Kt_p >= 0.
As q->0 the blocks of degree <= a become unconstrained: this is exactly the derivative problem over designs. Same at r->0.

Transfer lemma (hand proof). Assume at an end point: (i) all forced equalities and gradient conditions hold, (ii) F/(qr) >= tau h with tau>0,
(iii) scaled blocks are >= c>0 on the complement of the forced null vectors, (iv) the rank of the equality system is constant near the end point.
Then certificates exist for all p in a one-sided neighbourhood.
Proof: project the end-point kernel onto the equalities at p; this moves it continuously. G_p -> G_end in C^2 since a>=4. Both functions vanish with
zero gradient on the same triples, so |F_p - F_end|/(qr) <= o(1) h. Blocks: Schur complement, since the low block is K0/(qr)+O(1).

## 3. Uniqueness (given a certificate with strict margin at that p)

A minimiser mu has every triple of support points in the zero-slack list T, and its moment vectors lie in the forced null spaces.
R^3: exhaustive search over all 5 possible first pairs: every maximal set of lines with all triples in T has exactly 16 lines and is the icosahedron+dodecahedron up to isometry.
     The matrix (|x.y|^p) is positive definite on sum-zero vectors for 6<=p<=8 (min eigenvalue .277 to .516), so the weights are unique.
E7:  no triple in T contains both 1/2 and 1/3, so every support line has exactly the root profile or exactly the dual profile, including its own mass.
     Pair LPs exclude root-root at 1/sqrt3, dual-dual at 1/sqrt3 and at 0, root-dual at 1/2, for 4<=p<6.
     Lift roots r to (r,0) and dual vectors s (norm 3/2) to (s,1/sqrt2): all vectors have norm 2 and integer products, so they lie in a root lattice of rank <= 8 containing u=(0,sqrt2).
     Unless that lattice is E8 there are at most 63 root lines and 16 dual lines, so the total mass 63 m_R + 28 m_S = 1 cannot be reached. In E8 all 63+28 lines are needed.
E6:  same with (s, omega), omega in the dual of A2, norm 2/3. Pair LPs show a line that sees 1/4 has exactly the dual profile, and the signs are balanced. Outside E8: at most 36 and 15 lines, against 36 and 27 needed.
The LPs were run in floating point at 9 values of p; the lattice counts are by hand.

## 4. Pitfall worth checking in your own verifier
With test points only at h>1e-5 the E7 and E6 kernels passed while their Hessian at (0,0,0) and at a few repeated triples was slightly negative (about -1e-4),
hidden by a |u|^3 or quartic term. Impose the Hessian condition at every configuration triple explicitly.

## 5. Margins (tau: F/(qr) >= tau h with every forced equality and gradient imposed; blocks >= tau/10)

R^3, polynomial kernel K=8, degree 18
 p    6       6.001   6.01    6.05    6.1     6.5     7       7.5     7.9     7.95    7.99    7.999   8
 tau  1.19e-4 1.19e-4 1.20e-4 1.22e-4 1.25e-4 1.49e-4 1.76e-4 1.97e-4 2.12e-4 2.13e-4 2.15e-4 2.14e-4 2.14e-4

R^7 E7+E7*, K=7, degree 14 plus |u|^3,|u|^5 type functions
 p    4       4.01    4.05    4.2     4.5     5       5.5     5.8     5.95    5.99    6
 tau  5.54e-4 5.22e-4 5.39e-4 5.01e-4 4.84e-4 3.89e-4 3.53e-4 3.22e-4 2.85e-4 2.87e-4 3.42e-4
 purely polynomial kernel K=8, degree 16: 7.6e-5 (p=4), 3.7e-5 (p=5), 2.1e-5 (p=6)

R^6 E6+E6*, K=8, degree 18 plus |u|^3,|u|^5 type functions
 p    4.1     4.25    4.5     5       5.5     5.9     5.99    6
 tau  2.4e-5* 8.85e-5 1.79e-4 3.29e-4 4.39e-4 4.83e-4 4.84e-4 4.90e-4
 p=4: K=8/deg18 -4.7e-5;  K=10/deg20 +1.2e-6*;  K=12/deg22 +2.8e-5*
 p=4.01: K=10/deg20 +7.4e-6*
 (* cutting planes not fully converged: isolated violations of size 1e-5 to 3e-4 remained when time ran out)

One kernel, linear in p, on a whole interval (min over 41 p-values, 60,000 random triples each)
 R^3  [6,8]      tau 1.20e-4   min F/(qr h) 9.8e-5   min block eigenvalue 1.1e-5   425 unknowns
 E7   [4,6]      tau 2.74e-4   min F/(qr h) 2.4e-4   min block eigenvalue 1.3e-4   401 unknowns
 E6   [4.2,4.5]  tau 6.6e-5    min F/(qr h) 6.1e-5   min block eigenvalue 1.3e-5   671 unknowns
 E6   [4.5,6]    tau 1.43e-4   min F/(qr h) 3.8e-6 (one isolated dip at p=4.69, otherwise about 1.4e-4)   min block eigenvalue 4.3e-5   507 unknowns  (K=7, deg 16)
 E6   [4.05,4.2] tau 2.7e-5, not finished: isolated violations up to -9.7e-5
 A kernel constant in p fails for R^3 (tau -8.0e-4), so linear is the lowest degree that works there.
Estimated p-subintervals if p is a fourth interval variable: about 16 (R^3) and 23 (E7), before box overestimation.

Direct search for better measures (random starts, all optimisers land on the conjectured configuration, none lower):
 R^3 p=6.1, 7.9;  E7 p=4.1, 5.8;  E6 p=4.02, 4.05, 4.25, 4.5, 5, 5.9;  D4 p=4.1, 5, 5.9.

## 6. D4+D4* at p=5: still undecided, evidence leans towards sharp
 plain bound, gap to E* = 0.0962775 :  K7/deg14 1.0e-5;  K8/deg12+3 5.9e-6;  K10/deg18+3 3.6e-6;  K10/deg22+4 2.3e-6;  K12/deg22+4 9.5e-7;  K14/deg26+4 about 4e-7
 margin with equalities:                K8/deg18+2 -7.1e-5;  K12/deg24+2 -1.4e-5;  K14/deg28+2 -4.9e-6
 finite-set test: on all 889 triples with angles in 5-degree steps the bound is sharp to 6e-9, so no obstruction shows there.
 The numbers fall steadily towards zero but never cross it. No certificate at p=5 was found, and no proof that three points fail.
