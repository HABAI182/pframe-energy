"""Facially reduced, equality-constrained margin SDP.
Unknown B_k with A_k = N_k B_k N_k^T (N_k = complement of forced kernel); L = E*.
Contacts: slack = 0 and tangential gradient = 0, eliminated through an explicit null space.
maximise tau s.t. slack(G) >= tau*h(G) on samples, h = min(cap, min_c |G-G_c|^2), B_k >= 0 [optionally B_k >= tau_B I].
usage: m p K d [rounds]"""
import os, sys, time; os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import numpy as np, scipy.sparse as sp, clarabel
from pf_model import *

KAP = float(os.environ.get('KAP', '0.1'))
def contact_list(O):
    out = []
    for k in contacts(O, 13): 
        for sg in ((1, -1) if k[3] == 0 else (k[3],)): out.append((*k[:3], sg))
    # merge duplicates caused by rounding
    res = []
    for c in out:
        if not any(c[3] == r[3] and max(abs(np.subtract(c[:3], r[:3]))) < 1e-8 for r in res): res.append(c)
    return res

def equality_rows(M, CL, conv=float, P=None):
    """Rows (R, r) with R x = r encoding value/gradient conditions; also a label per row."""
    if P is None: P = np.array([c[:3] for c in CL])
    sg = [c[3] for c in CL]; (Rv, Rg, _), (fv, fg, _) = M.jets(P, sg, conv); R, r, lab = [], [], []
    for n, c in enumerate(CL):
        g = np.array(c[:3], float); D = 1 + 2 * c[3] * g.prod() - (g ** 2).sum()
        R.append(Rv[n]); r.append(('v', n, None)); lab.append(('value', n))
        nz = [0, 1, 2]   # kink slopes at zero coordinates are forced to vanish too (energy is C^2 along atom motions)
        if D > 1e-9:
            for i in nz: R.append(Rg[n, i]); r.append(('g', n, i)); lab.append(('grad', n, i))
        elif g[1] < 1 - 1e-9:    # rank two boundary point: gradient parallel to grad D (interior zero coordinates are free)
            p = P[n]; s_ = conv(int(c[3])); dD = [s_ * p[1] * p[2] - p[0], s_ * p[0] * p[2] - p[1], s_ * p[0] * p[1] - p[2]]
            piv = int(np.argmax([abs(float(z)) if i in nz else -1 for i, z in enumerate(dD)]))
            for i in nz:
                if i != piv:
                    q = dD[i] / dD[piv]; R.append(Rg[n, i] - Rg[n, piv] * q); r.append(('t', n, (i, piv, q))); lab.append(('tang', n, i))
    rhs = lambda L: np.array([fv[n] - L if t == 'v' else fg[n, a] if t == 'g' else fg[n, a[0]] - fg[n, a[1]] * a[2] for t, n, a in r])
    return np.array(R), rhs, lab

def complement(Nk, q):
    if len(Nk) == 0: return np.eye(q)
    u, s, vt = np.linalg.svd(Nk); r = int((s > 1e-7 * s[0]).sum()); return vt[r:].T
def lift(M, Ns):
    """x = Lf b, where b collects svec-free upper triangles of B_k."""
    off = [0]; blocks = []
    for k in range(M.K + 1):
        N = Ns[k]; r = N.shape[1]; i, j = M.idx[k]; a, b = np.triu_indices(r)
        blk = N[i][:, a] * N[j][:, b] + np.where(a != b, 1, 0) * N[i][:, b] * N[j][:, a]
        blocks.append(blk); off.append(off[-1] + len(a))
    return np.asarray(__import__("scipy.linalg",fromlist=["x"]).block_diag(*blocks)), off, [N.shape[1] for N in Ns]

def ang(a, b, psi):
    U, V = np.cos(a), np.cos(b); T = U * V + np.sin(a) * np.sin(b) * np.cos(psi); return np.array([U, V, abs(T)]).T, np.where(T < 0, -1, 1), np.stack([a, b, psi], 1)
class Sampler:
    def __init__(s, CL, seed=0, cap=0.04):
        s.rng = np.random.default_rng(seed); s.CL = CL; s.cap = cap; pts = []
        for c in CL:
            for pr in set(__import__('itertools').permutations(range(3))):
                u, v, t = [c[i] for i in pr]; den = np.sqrt(max((1 - u * u) * (1 - v * v), 0))
                psi = np.arccos(np.clip((c[3] * t - u * v) / den, -1, 1)) if den > 1e-12 else np.pi / 2
                pts.append((np.arccos(min(u, 1)), np.arccos(min(v, 1)), psi))
        s.pts = np.unique(np.round(pts, 9), axis=0); s.cg = np.array([c[:3] for c in CL]); s.cs = np.array([c[3] for c in CL])
    def h(s, G, sg):
        # quadratic distance plus linear terms: zero coordinates (kinks), D (coplanar contacts), 1-G (coincident triple)
        S = np.sort(G, 1); D = 1 + 2 * sg * G.prod(1) - (G ** 2).sum(1); c = s.cg; cD = 1 + 2 * s.cs * c.prod(1) - (c ** 2).sum(1); one = c[:, 0] > 1 - 1e-9
        d = ((S[:, None] - c[None]) ** 2).sum(2) + KAP * (np.maximum(D, 0)[:, None] * ((cD < 1e-9) & ~one)[None] + (3 - S.sum(1))[:, None] * one[None])
        d += (sg[:, None] != s.cs[None]) * 9.; return np.minimum(d.min(1), s.cap)
    def fix(s, a, b, psi, hmin=2e-6):
        a = abs(a); b = abs(b); a = np.where(a > np.pi / 2, np.pi - a, a); b = np.where(b > np.pi / 2, np.pi - b, b); psi = abs(psi) % (2 * np.pi); psi = np.where(psi > np.pi, 2 * np.pi - psi, psi)
        G, sg, _ = ang(a, b, psi); h = s.h(G, sg); k = h > hmin; return G[k], sg[k], h[k]
    def glob(s, n):
        r = s.rng; a, b = r.uniform(0, np.pi / 2, (2, n)); psi = r.uniform(0, np.pi, n); e = r.random(n); psi = np.where(e < .12, 0, np.where(e < .24, np.pi, psi)); a = np.where((e > .9), np.pi / 2, a); return s.fix(a, b, psi)
    def near(s, n, lo=-2.3, hi=-.4):
        r = s.rng; c = s.pts[r.integers(0, len(s.pts), n)]; d = r.normal(size=(n, 3)) * 10 ** r.uniform(lo, hi, (n, 1)); d *= r.random((n, 3)) < .8
        return s.fix(*(c + d).T)

def psd_cones(off, rs):
    cones, sel = [], []
    for k, q in enumerate(rs):
        a, b = np.triu_indices(q); o = np.argsort(b * (b + 1) // 2 + a); sel.append((off[k] + o, np.where(a[o] == b[o], 1., np.sqrt(2)), a[o] == b[o])); cones.append(clarabel.PSDTriangleConeT(q))
    return cones, sel

def solve(Zb, b0, RZ, r0, h, off, rs, tb=0.0, lmi=(), tmax=1e3, tol=1e-10, tl=60):
    """b = b0 + Zb y ; r0 - RZ y - tau h >= 0 (rows already scaled); B_k - tb*tau*I psd."""
    ny = Zb.shape[1]; Al = [np.hstack([RZ, h[:, None]]), np.hstack([np.zeros((1, ny)), [[1.]]])]; bl = [r0, [tmax]]
    cones = [clarabel.NonnegativeConeT(len(r0) + 1)]; pc, sel = psd_cones(off, rs)
    for (ix, w, dg) in sel: Al.append(np.hstack([-Zb[ix] * w[:, None], tb * dg[:, None] * 1.])); bl.append(b0[ix] * w)
    for R_, k_, d_, q_ in lmi: Al.append(np.hstack([R_, d_[:, None]])); bl.append(k_); pc.append(clarabel.PSDTriangleConeT(q_))
    q = np.zeros(ny + 1); q[-1] = -1; st = clarabel.DefaultSettings(); st.verbose = False; st.time_limit = tl; st.max_threads = 1
    st.tol_gap_abs = st.tol_gap_rel = st.tol_feas = tol
    r = clarabel.DefaultSolver(sp.csc_matrix((ny + 1, ny + 1)), q, sp.csc_matrix(np.vstack(Al)), np.concatenate(bl), cones + pc, st).solve()
    return np.array(r.x[:-1]), r.x[-1], str(r.status), np.array(r.z)

def setup(m, p, K, d, verbose=True):
    C = configs(); O = C[m]; E, w = energy(m, p, C); M = Model(m, p, K, d); CL = contact_list(O)
    Ns = [complement(n, q) for n, q in zip(null_vectors(M, O, w), M.q)]; Lf, off, rs = lift(M, Ns)
    R, rhs, lab = equality_rows(M, CL); r = rhs(E); RL = R @ Lf
    U, s, Vt = np.linalg.svd(RL); rk = int((s > 1e-9 * s[0]).sum()); b0 = Vt[:rk].T @ ((U[:, :rk].T @ r) / s[:rk]); res = abs(RL @ b0 - r).max(); Z = Vt[rk:].T
    if verbose: print(f"m{m} p{p} K{K} d{d}: blocks {rs}, unknowns {Lf.shape[1]}, equality rows {len(r)} rank {rk} (sv tail {s[max(0,rk-3):rk+2]}), residual {res:.1e}, |b0| {np.linalg.norm(b0):.2e}, free {Z.shape[1]}", flush=True)
    return dict(M=M, O=O, E=E, w=w, CL=CL, Ns=Ns, Lf=Lf, off=off, rs=rs, b0=b0, Z=Z, res=res, rk=rk)

def _unsvec(v, q):
    W = np.zeros((q, q)); e = 0
    for b in range(q):
        for a in range(b + 1): W[a, b] = v[e] / (1 if a == b else np.sqrt(2)); e += 1
    return W
def local_rows(M, CL, LZ, Lb, kap):
    """Linear functionals (row R, const r, tau coefficient c): r - R y - c tau >= 0, and Hessian LMIs in svec form."""
    P = np.array([c[:3] for c in CL]); sg = np.array([float(c[3]) for c in CL]); (Rv, Rg, Rh), (fv, fg, fh) = M.jets(P, sg)
    G = lambda n, i: (-Rg[n, i] @ LZ, fg[n, i] - Rg[n, i] @ Lb)            # value = const + row.y
    lin, lmi = [], []
    for n, c in enumerate(CL):
        g = P[n]; D = 1 + 2 * sg[n] * g.prod() - (g ** 2).sum(); Z = [i for i in range(3) if g[i] < 1e-9]
        if g[0] > 1 - 1e-9: r, k = G(n, 0); lin.append((r, -k, kap)); continue   # -dS >= kap tau
        HD = np.full((3, 3), 0.) - 2 * np.eye(3); s_ = sg[n]
        for i, j, l in ((0, 1, 2), (0, 2, 1), (1, 2, 0)): HD[i, j] = HD[j, i] = 2 * s_ * g[l]
        dD = 2 * np.array([s_ * g[1] * g[2] - g[0], s_ * g[0] * g[2] - g[1], s_ * g[0] * g[1] - g[2]]); lr, lk = np.zeros(LZ.shape[1]), 0.; B = np.eye(3)
        if abs(D) < 1e-9:
            pv = int(np.argmax(abs(dD))); r, k = G(n, pv); lr, lk = r / dD[pv], k / dD[pv]; lin.append((-lr, lk, kap)); B = np.linalg.svd(dD[None])[2][1:].T
        for i in (): r, k = G(n, i); lin.append((-(r - lr * dD[i]), k - lk * dD[i], kap))
        Hr = -np.einsum('ijv,vy->ijy', Rh[n], LZ) - HD[:, :, None] * lr; Hk = fh[n] - Rh[n] @ Lb - HD * lk
        Hr = np.einsum('ia,ijy,jb->aby', B, Hr, B); Hk = B.T @ Hk @ B; q = len(Hk); a, b = np.triu_indices(q); o = np.argsort(b * (b + 1) // 2 + a); a, b = a[o], b[o]; w = np.where(a == b, 1, np.sqrt(2))
        lmi.append((-Hr[a, b] * w[:, None], Hk[a, b] * w, 2. * (a == b), q))
    return lin, lmi

if __name__ == "__main__":
    m, p, K, d = int(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3]), eval(sys.argv[4]); rounds = int(sys.argv[5]) if len(sys.argv) > 5 else 6; tb = float(sys.argv[6]) if len(sys.argv) > 6 else 0
    t0 = time.time(); S = setup(m, p, K, d)
    if S['res'] > 1e-8: print("INCONSISTENT equality system"); sys.exit()
    M, E = S['M'], S['E']; sm = Sampler(S['CL']); LZ = S['Lf'] @ S['Z']; Lb = S['Lf'] @ S['b0']
    def rows(G, sg, h): R, f = M.rows(G, sg); return R @ LZ / h[:, None], (f - E - R @ Lb) / h, np.ones(len(h))
    A = [np.concatenate(z) for z in zip(rows(*sm.glob(1200)), rows(*sm.near(1500)))]
    lin, lmi = local_rows(M, S['CL'], LZ, Lb, KAP); LR = [np.array(z) for z in zip(*lin)]; best = -1e9
    def descend(y, n=400, steps=40):
        """Vectorised random local descent of slack/h in (a,b,psi) from many starts; finds narrow dips."""
        r = sm.rng; e = r.random(n); q = np.stack([np.pi / 2 - np.where(e < .4, 10 ** r.uniform(-3, 0, n), r.uniform(0, np.pi / 2, n)), r.uniform(0, np.pi / 2, n), r.uniform(0, np.pi, n)], 1)
        if len(CUT): q[:len(CUT)] = CUT[:n]
        st = np.full(n, .2); st[:len(CUT)] = .01
        def ev(q):
            G, sg, _ = ang(*q.T); h = sm.h(G, sg); ok = h > 2e-6; h = np.maximum(h, 2e-6); R, b_, _ = rows(G, sg, h); return np.where(ok, b_ - R @ y, 9.), (R, b_, np.ones(n))
        v, A_ = ev(q); 
        for _ in range(steps):
            t = q + st[:, None] * r.normal(size=q.shape) * (r.random(q.shape) < .7); t[:, :2] = np.clip(t[:, :2], 1e-6, np.pi / 2); t[:, 2] = np.clip(t[:, 2], 0, np.pi); w, W_ = ev(t); k = w < v
            q[k], v[k] = t[k], w[k]; st = np.where(k, st * 1.3, st * .8)
            for a_, b_ in zip(A_, W_): a_[k] = b_[k]
        return v, A_
    CUT = np.zeros((0, 3))
    if os.environ.get('CUTS'):                    # verifier counterexamples: lines "sg U V T"
        z = np.loadtxt(os.environ['CUTS'], ndmin=2); u_, v_ = z[:, 1], z[:, 2]; CUT = np.stack([np.arccos(u_), np.arccos(v_), np.arccos(np.clip((z[:, 0] * z[:, 3] - u_ * v_) / np.sqrt((1 - u_ ** 2) * (1 - v_ ** 2)), -1, 1))], 1)
    for it in range(rounds):
        y, tau, stt, z = solve(S['Z'], S['b0'], *[np.concatenate(z) for z in zip(A, LR)], S['off'], S['rs'], tb, lmi)
        T = [np.concatenate(q) for q in zip(rows(*sm.glob(30000)), rows(*sm.near(30000)), descend(y)[1])]; v = T[1] - T[0] @ y; lo = v.min()
        sl = (LR[1] - LR[0] @ y).min(); he = min(np.linalg.eigvalsh((lambda W: W + np.triu(W, 1).T)(_unsvec(k_ - R_ @ y, q_)))[0] for R_, k_, d_, q_ in lmi)
        print(f"  [slope {sl:.1e} hess {he:.1e}]", end='')
        print(f"  it{it} {stt} tau {tau:.4e}  true min slack/h {lo:.4e}  viol {(v<tau-1e-3*abs(tau)).sum()} rows {len(A[1])} t{time.time()-t0:.0f}", flush=True)
        if min(lo, sl / KAP, he / 2) > best:
            best = min(lo, sl / KAP, he / 2); os.makedirs("../workspace/runs", exist_ok=True); b = S['b0'] + S['Z'] @ y
            np.savez(f"../workspace/runs/p2_{m}_{p:g}_{K}_{str(d).replace(' ','')}{os.environ.get('TAG','')}.npz", x=S['Lf'] @ b, tau=tau, lo=lo)
        i = np.argsort(v)[:6000]; i = i[v[i] < tau - 1e-2 * abs(tau)]
        if len(i) == 0 or best > .6 * tau > 0: break
        i = np.concatenate([i[:150], np.arange(60000 - 60000 + len(v) - 400, len(v))[v[-400:] < .8 * tau], sm.rng.permutation(i)[:450]]); keep = A[1] - A[0] @ y < tau + .3 * abs(tau) + 1
        A = [np.concatenate([a, q[i]]) for a, q in zip(A, T)]
    b = S['b0'] + S['Z'] @ y
    for k, q in enumerate(S['rs']):
        B = np.zeros((q, q)); a, c = np.triu_indices(q); B[a, c] = b[S['off'][k]:S['off'][k + 1]]; B[c, a] = B[a, c]; print("   k", k, " ".join("%.1e" % e for e in np.linalg.eigvalsh(B)[::-1]))
