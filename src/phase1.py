"""Reproduce phase0 numbers without modifying phase0."""
import subprocess, sys, re, json, numpy as np
from pf_model import *
def job(*a): return subprocess.Popen([sys.executable, *map(str, a)], cwd="../phase0", stdout=subprocess.PIPE, text=True)
C = configs(); cs = ((3, 7, 3.8e-8), (7, 5, 6.8e-7), (6, 5, 8.3e-7)); js = [(job("verify.py", m, float(p), 6, 8), job("lp2.py", m, float(p))) for m, p, _ in cs]; res = {}
for (m, p, claim), (a, b) in zip(cs, js):
    s, l = a.communicate()[0].strip(), b.communicate()[0].strip(); x = np.load(f"../phase0/sol_{m}_{float(p)}_6_8.npy"); M = Model(m, p, 6, 8); ev = []; o = 1
    for k in range(7):
        A = np.zeros((9, 9))
        for j in range(9):
            for i in range(j + 1): A[i, j] = A[j, i] = x[o + j * (j + 1) // 2 + i]
        o += 45; ev.append(np.linalg.eigvalsh(A)[::-1].tolist())
    E, w = energy(m, p, C); co = contacts(C[m]); N = null_vectors(M, C[m], w); G = lambda t: float(re.search(t + r"\s*([-\d.e+]+)", s).group(1))
    res[f"m{m}_p{p}"] = dict(energy=E, orbit_weights=w.tolist(), gap_claimed_in_brief=claim, gap_reproduced=G("  gap"), min_slack_after_descent=G("after descent"), two_point_LP=l, raw_verify_output=s, block_sizes=[9] * 7, eigenvalues=ev,
        numerical_rank_1e_6=[int(sum(z > 1e-6 for z in e)) for e in ev], forced_kernel_dimensions=[int(np.linalg.matrix_rank(n, 1e-7)) if len(n) else 0 for n in N], distinct_contact_triples=len(co), contact_triples=[[float(z) for z in k[:3]] + [int(k[3])] for k in sorted(co)])
json.dump(res, open("../workspace/phase1_baseline.json", "w"), indent=1); open('../workspace/logs/phase1_summary.txt','w').write(str({k: (v["gap_claimed_in_brief"], v["gap_reproduced"], v["two_point_LP"], v["numerical_rank_1e_6"], v["forced_kernel_dimensions"], v["distinct_contact_triples"]) for k, v in res.items()}))
