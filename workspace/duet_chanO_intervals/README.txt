p-frame energy: closing the open rows of the 2019 Bilyk-Glazyrin-Matzke-Park-Vlasiuk table (arXiv 1908.00885, Table 1)
R^3 icosahedron+dodecahedron (6,8);  R^7 E7+E7* (4,6);  R^6 E6+E6* (4,6);  R^4 D4+D4* (4,6).
Status: floating point (double). Strong numerical evidence plus hand arguments. NOT a proof, nothing certified with intervals.

KEY IDEA (sdp.py)   a = left end, q = p-a, r = a+2-p.
 |t|^p = (r/2)|t|^a + (q/2)|t|^(a+2) + q r G_p(t); G_p is analytic in p up to and including both ends.
 F_p/(q r) = avg G_p - Et(p) - sum_cyc Kt_p, with the PSD condition on Kt_p + K0_p/(q r).
 At q=0 or r=0 this IS the derivative problem (minimise |t|^a log|t| over designs, or maximise |t|^(a+2) log|t|).
 margin tau: F_p/(q r) >= tau*h, h ~ squared distance to the configuration triples (capped at .15),
             blocks >= rho*tau on the complement of the forced null space, all forced equalities and gradients imposed.
FILES
 conf.py weights.py   configurations; exact weights and end-point expansions (sympy)
 sdp.py ipm.py        kernel basis, forced equalities, margin SDP, dense interior-point solver
 t5.py                single p:   EXT=x RHO=.1 TL=60 python3 t5.py R3 8 18 1       (argument q=p-a, or rX meaning p=a+2-X; 0 and r0 are the exact ends)
 joint.py             one kernel linear in p on a whole interval:  RHO=.1 python3 joint.py R3 8 18 0 2 0 2 5 110
                      RHO=.5 NPSD=25 TAG=r5 python3 joint.py E7 7 14 2 2 0 2 5 300
 verify.py            separate long-double check from raw vectors, unscaled inequality
 t11.py               Hessian-level check next to every configuration triple (needed: a grid with h>1e-5 misses it)
 lip.py               estimate of the number of p-subintervals for interval arithmetic
 uniq.py              uniqueness: exhaustive clique search (R3), pair LPs (E7, E6)
 hunt.py              direct search for lower-energy measures
 gap.py fdual.py      plain three-point bound without equalities (D4), finite-set obstruction search
 joint_*.npz sol_*.npy  stored kernels;  sweep*.log j*.log  raw output
Set OMP_NUM_THREADS=1. Needs numpy scipy sympy (clarabel only for the old margin() routine).
KNOWN LIMITS: sampling is random, not exhaustive; E6 below p about 4.1 has a very small margin; D4 undecided.
