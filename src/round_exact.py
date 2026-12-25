"""Round a float certificate to an exact one over the number field.  usage: m p K d bits [TAG]"""
import sys, json, time, os; os.environ.setdefault("OPENBLAS_NUM_THREADS", "4")
import numpy as np, scipy.linalg as sl
from flint import fmpq, fmpq_mat, fmpq_poly, ctx
from pf_model import *; from field import *
from p2_sdp import contact_list, equality_rows
ctx.prec = 300
def fl(A): return np.vectorize(float, otypes=[float])(A)

def exact_energy(O, p, vals, F):
    def mean(A, B):
        r = np.array([recognise(abs(z), vals) for z in (A[:1] @ B.T)[0]], object); return sum((x ** p for x in r), F(0)) / len(B)   # orbits: any base point
    M = [[mean(A, B) for B in O] for A in O]; dt = M[0][0] * M[1][1] - M[0][1] * M[1][0]
    x = [(M[1][1] - M[0][1]) / dt, (M[0][0] - M[1][0]) / dt]; E = (x[0] + x[1]).inv(); return E, [x[0] * E, x[1] * E]

def exact_null(M, O, w, vals, F, k):
    """Reduced echelon basis over F of the forced kernel of A_k."""
    X = np.vstack(O); ty = np.concatenate([[i] * len(o) for i, o in enumerate(O)]); q = M.q[k]; cand = []
    tab = {}
    for z in (O[0][0], O[1][0]):
        u = X @ z; u[abs(u) < 1e-12] = 0; sgn = np.where(u < 0, -1, 1); Y = X * sgn[:, None]; U = abs(u)
        seen = set()
        for y0 in range(len(X)):
            t = Y @ Y[y0]; t[abs(t) < 1e-12] = 0
            from collections import Counter
            cnt = Counter((round(U[y], 9), round(t[y], 9), int(ty[y])) for y in range(len(X)))
            key = (round(U[y0], 9), tuple(sorted(cnt.items())))
            if key in seen: continue
            seen.add(key); u0 = recognise(U[y0], vals); v = [F(0)] * q
            for (uy, ty_, o), c in cnt.items():
                e = recognise(uy, vals); s = recognise(abs(ty_), vals) * (1 if ty_ >= 0 else -1); kk = (uy, ty_, float(u0))
                if kk not in tab: tab[kk] = Q_exact(M, u0, e, s, k)
                ph = PHI(M, k, e, F); cf = tab[kk] * w[o] * fmpq(c, len(O[o]))
                v = [a + b * cf for a, b in zip(v, ph)]
            if not all(a.is0() for a in v): cand.append(v)
    rows, piv = [], []
    for v in cand:
        for r, j in zip(rows, piv): c = v[j]; v = [a - c * b for a, b in zip(v, r)]
        if all(a.is0() for a in v): continue
        j = int(np.argmax([abs(float(a)) for a in v])); iv = v[j].inv(); v = [a * iv for a in v]
        rows = [[a - r[j] * b for a, b in zip(r, v)] for r in rows]; rows.append(v); piv.append(j)
    return rows, piv
def Q_exact(M, a, b, c, k):
    n2 = M.m - 3; t = c - a * b; w = (1 - a * a) * (1 - b * b); P = [a * 0 + 1, t]
    for j in range(1, k): P.append((t * P[j] * (2 * j + n2) - w * P[j - 1] * j) / (j + n2))
    return P[k]
_phi = {}
def PHI(M, k, a, F):
    key = (k, str(a.p))
    if key not in _phi: _phi[key] = M.phi(k, a)
    return _phi[key]

if __name__ == "__main__":
    m, p, K, d, bits = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), eval(sys.argv[4]), int(sys.argv[5]); tag = sys.argv[6] if len(sys.argv) > 6 else ''
    t0 = time.time(); C = configs(); O = C[m]; F, vals = gram_values(m); M = Model(m, p, K, d)
    E, w = exact_energy(O, p, vals, F); print("E* =", E, "\nw  =", w)
    data = np.load(f"../workspace/runs/p2_{m}_{p}_{K}_{str(d).replace(' ','')}{tag}.npz"); A = M.unpack(data['x'])
    nulls = [exact_null(M, O, w, vals, F, k) for k in range(K + 1)]; print("kernel dims", [len(n[0]) for n in nulls], f"t{time.time()-t0:.0f}")
    for k, (r, pv) in enumerate(nulls):
        if r: print("  float kernel residual", k, abs(A[k] @ fl(np.array(r, object)).T).max())
    CL = contact_list(O); P = np.empty((len(CL), 3), object)
    for i, c in enumerate(CL):
        for j in range(3): P[i, j] = recognise(c[j], vals)
    R, rhs, lab = equality_rows(M, CL, lambda z: F(z), P); r = rhs(E); print("exact rows", R.shape, f"t{time.time()-t0:.0f}", flush=True)
    # A_k = N B N^T with B = A[free,free]; express every equation in the B unknowns
    cols, names, bf, frees = [], [], [], []
    for k in range(K + 1):
        rows, piv = nulls[k]; q = M.q[k]; free = [j for j in range(q) if j not in piv]; frees.append(free)
        N = {j: [(j, F(1))] + [(pv, -rw[j]) for rw, pv in zip(rows, piv)] for j in free}
        pos = {}; 
        for e, (i, j) in enumerate(zip(*M.idx[k])): pos[(i, j)] = pos[(j, i)] = M.off[k] + e
        for x in range(len(free)):
            for y in range(x, len(free)):
                acc = {}
                for i, ci in N[free[x]]:
                    for j, cj in N[free[y]]:
                        # monomial row entry of (i,j), i!=j, already carries the factor 2
                        f = ci * cj; e = pos[(i, j)]; mult = 1 if x == y else 2
                        f = f * mult; f = f / 2 if i != j else f
                        acc[e] = acc[e] + f if e in acc else f
                col = sum((R[:, e] * f for e, f in acc.items())); cols.append(col); names.append((k, x, y)); bf.append(A[k][free[x], free[y]])
    Rb = np.array(cols, object).T; Rf = fl(Rb); rf = fl(r); bf = np.array(bf); print("system", Rb.shape, "float residual", abs(Rf @ bf - rf).max(), f"t{time.time()-t0:.0f}", flush=True)
    nr = np.linalg.norm(Rf, axis=1); sc = np.where(nr > 1e-12, 1 / np.maximum(nr, 1e-300), 0); _, sv, _ = np.linalg.svd(Rf * sc[:, None]); rk = int((sv > 1e-9 * sv[0]).sum())
    _, _, prow = sl.qr((Rf * sc[:, None]).T, pivoting=True, mode='economic'); I = sorted(prow[:rk])
    _, Rq, pcol = sl.qr(Rf[I] * sc[I][:, None], pivoting=True, mode='economic'); J = sorted(pcol[:rk]); print("rank", rk, "pivot cond", np.linalg.cond(Rf[np.ix_(I, J)] * sc[I][:, None]))
    b = [None] * len(bf); Js = set(J); D = 1 << bits
    for j in range(len(bf)):
        if j not in Js: b[j] = F(fmpq(round(bf[j] * D), D))
    red = []
    for i in I:
        t = r[i]
        for j in range(len(bf)):
            if j not in Js: t = t - Rb[i, j] * b[j]
        red.append(t)
    dg = F.deg; n = rk * dg; Mx = [[fmpq(0)] * n for _ in range(n)]; rh = [[fmpq(0)] for _ in range(n)]; gen = [F(*([0] * e + [1])) for e in range(dg)]
    for a, i in enumerate(I):
        for e, v in enumerate(red[a].coeffs()): rh[a * dg + e][0] = v
        for c, j in enumerate(J):
            for f in range(dg):
                for e, v in enumerate((Rb[i, j] * gen[f]).coeffs()): Mx[a * dg + e][c * dg + f] = v
    sol = fmpq_mat(Mx).solve(fmpq_mat(rh)); print("solved", n, f"t{time.time()-t0:.0f}", flush=True)
    for c, j in enumerate(J): b[j] = F(*[sol[c * dg + f, 0] for f in range(dg)])
    bad = sum(not (sum((Rb[i, j] * b[j] for j in range(len(b))), F(0)) - r[i]).is0() for i in range(len(r)))
    corr = max(abs(float(b[j]) - bf[j]) for j in J); print("exact equations violated:", bad, "of", len(r), " max pivot correction", corr)
    ht = max(max(len(str(z.p)), len(str(z.q))) for x in b for z in x.coeffs()); print("max digits", ht)
    def ser(x): return [str(z) for z in x.coeffs()]
    B = []; it = iter(b)
    for k in range(K + 1): n_ = len(frees[k]); B.append([ser(next(it)) for x in range(n_) for y in range(x, n_)])
    cert = dict(m=m, p=p, K=K, degrees=M.ds, field=F.name, modulus=[str(F.mod[i]) for i in range(dg + 1)], L=ser(E), weights=[ser(x) for x in w],
                contacts=[[ser(P[i, j]) for j in range(3)] + [int(CL[i][3])] for i in range(len(CL))],
                kernels=[[[ser(x) for x in v] for v in nl[0]] for nl in nulls], kernel_pivots=[nl[1] for nl in nulls], blocks_upper=B,
                convention="A_k = N B N^T; N columns v_j = e_j - sum_r kernel_r[j] e_pivot_r for j not a pivot; basis phi_{k,i}(a) = a^(k mod 2) T_i(2a-1)")
    fn = f"../workspace/cert_m{m}_p{p}{tag}.json"; json.dump(cert, open(fn, "w")); print(fn, os.path.getsize(fn), "bytes", f"t{time.time()-t0:.0f}")
