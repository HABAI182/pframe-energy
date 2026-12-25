"""Common model for the 3-point p-frame bound.

Slack, written per sign sector sg in {+1,-1} (sign of <x,y><y,z><x,z>), in U,V,T = absolute inner products:
  s_sg(U,V,T) = (U^p+V^p+T^p)/3 - L - G_sg(U,V;T) - G_sg(V,T;U) - G_sg(T,U;V)
  G_sg(a,b;c) = sum_k sum_ij A_k[i,j] phi_{k,i}(a) phi_{k,j}(b) Q_k(a,b;sg*c)
  phi_{k,i}(a) = (a if k odd else 1) * r_i(2a-1),   r_i = Chebyshev T_i,  i = 0..d_k
  Q_k(a,b;c) = ((1-a^2)(1-b^2))^{k/2} Pbar_k^{(m-1)}((c-ab)/sqrt(..)), Pbar_k zonal in R^{m-1}, Pbar_k(1)=1.
Domain: 0<=U,V,T<=1, D_sg = 1 + 2 sg UVT - U^2-V^2-T^2 >= 0.
"""
import numpy as np, itertools, math

def _frac(n):
    from flint import fmpq
    return fmpq(1, n)

def lines(V):
    out = []
    for v in V:
        v = np.array(v, float); v /= np.linalg.norm(v)
        if not any(abs(abs(v @ w) - 1) < 1e-9 for w in out): out.append(v)
    return np.array(out)

def configs():
    g = (1 + 5 ** .5) / 2; S = (1, -1); P = itertools.product
    ico = lines([(0, 1, s * g) for s in S] + [(1, s * g, 0) for s in S] + [(s * g, 0, 1) for s in S])
    dod = lines(list(P(S, repeat=3)) + [(0, g, s / g) for s in S] + [(g, s / g, 0) for s in S] + [(s / g, 0, g) for s in S])
    D8 = [tuple(a if k == i else b if k == j else 0 for k in range(8)) for i in range(8) for j in range(i + 1, 8) for a in S for b in S]
    E8 = np.array(D8 + [tuple(x / 2 for x in s) for s in P(S, repeat=8) if np.prod(s) == 1], float)
    def basis(perp): return np.linalg.svd(np.array(perp, float))[2][len(perp):]
    r = E8[0]; Q7 = basis([r])
    E7 = lines([v @ Q7.T for v in E8 if abs(v @ r) < 1e-9]); E7s = lines([v @ Q7.T for v in E8 if abs(v @ r - 1) < 1e-9])
    r2 = [v for v in E8 if abs(v @ r + 1) < 1e-9][0]; Q6 = basis([r, r2])
    E6 = lines([v @ Q6.T for v in E8 if abs(v @ r) + abs(v @ r2) < 1e-9])
    E6s = lines([v @ Q6.T for v in E8 if abs(v @ r - 1) < 1e-9 and abs(v @ r2) < 1e-9])
    return {3: [ico, dod], 7: [E7, E7s], 6: [E6, E6s]}

def energy(m, p, C=None):
    O = (C or configs())[m]
    M = np.array([[(abs(A @ B.T) ** p).mean() for B in O] for A in O])
    x = np.linalg.solve(M, np.ones(2)); E = 1 / x.sum()
    return E, x * E   # orbit weights (total mass)

def contacts(O, nd=10):
    """Distinct (U<=V<=T, sg) with orbit types; sg=0 when the product vanishes (point lies in both sectors)."""
    X = np.vstack(O); ty = np.concatenate([[i] * len(o) for i, o in enumerate(O)]); G = X @ X.T; n = len(X); d = {}
    G[abs(G) < 1e-12] = 0
    reps = [0, len(O[0])]
    for i in reps:
        for j in range(n):
            for k in range(n):
                a, b, c = G[i, j], G[i, k], G[j, k]; pr = a * b * c
                key = tuple(sorted(round(abs(z), nd) + 0.0 for z in (a, b, c))) + (0 if abs(pr) < 1e-9 else int(np.sign(pr)),)
                d.setdefault(key, set()).add(tuple(sorted((int(ty[i]), int(ty[j]), int(ty[k])))))
    return d

class Jet:
    """Second-order forward jets in 3 variables over numpy arrays (any dtype)."""
    __slots__ = ("v", "g", "h")
    def __init__(s, v, g, h): s.v, s.g, s.h = v, g, h
    @staticmethod
    def var(x, i, zero, one):
        g = [np.full_like(x, zero) for _ in range(3)]; g[i] = np.full_like(x, one)
        return Jet(x, g, [[np.full_like(x, zero) for _ in range(3)] for _ in range(3)])
    def __add__(s, o):
        if not isinstance(o, Jet): return Jet(s.v + o, s.g, s.h)
        return Jet(s.v + o.v, [a + b for a, b in zip(s.g, o.g)], [[s.h[i][j] + o.h[i][j] for j in range(3)] for i in range(3)])
    __radd__ = __add__
    def scale(s, c): return Jet(s.v * c, [a * c for a in s.g], [[s.h[i][j] * c for j in range(3)] for i in range(3)])
    def __neg__(s): return s.scale(-1)
    def __sub__(s, o): return s + (-o)
    def __rsub__(s, o): return (-s) + o
    def __mul__(s, o):
        if not isinstance(o, Jet): return s.scale(o)
        return Jet(s.v * o.v, [s.g[i] * o.v + s.v * o.g[i] for i in range(3)],
                   [[s.h[i][j] * o.v + s.g[i] * o.g[j] + s.g[j] * o.g[i] + s.v * o.h[i][j] for j in range(3)] for i in range(3)])
    __rmul__ = __mul__

class Model:
    def __init__(s, m, p, K, ds):
        s.m, s.p, s.K = m, p, K
        s.ds = [ds] * (K + 1) if isinstance(ds, int) else list(ds)
        s.q = [d + 1 for d in s.ds]
        s.off = np.concatenate([[0], np.cumsum([q * (q + 1) // 2 for q in s.q])]).astype(int); s.nv = int(s.off[-1])
        s.idx = [np.triu_indices(q) for q in s.q]
    def phi(s, k, a):
        x = 2 * a - 1; c = [x * 0 + 1, x]
        for _ in range(s.ds[k] - 1): c.append(2 * x * c[-1] - c[-2])
        c = c[:s.ds[k] + 1]
        return [a * z for z in c] if k % 2 else c
    def Q(s, a, b, c):
        n2 = s.m - 3; t = c - a * b; w = (1 - a * a) * (1 - b * b); P = [t * 0 + 1, t]   # 2*al = m-3
        for j in range(1, s.K):
            z = (2 * j + n2) * (t * P[j]) - j * (w * P[j - 1]); dv = j + n2
            P.append(z * (_frac(dv) if isinstance(z, Jet) and z.v.dtype == object else 1.0 / dv))
        return P[:s.K + 1]
    def columns(s, U, V, T, sg):
        """List over variables of sum over the 3 cyclic terms (arrays or Jets)."""
        cols = None
        for a, b, c in ((U, V, T), (V, T, U), (T, U, V)):
            Qs = s.Q(a, b, c * sg); out = []
            for k in range(s.K + 1):
                fa, fb = s.phi(k, a), s.phi(k, b)
                for i, j in zip(*s.idx[k]):
                    h = fa[i] * fb[j] if i == j else fa[i] * fb[j] + fa[j] * fb[i]
                    out.append(h * Qs[k])
            cols = out if cols is None else [x + y for x, y in zip(cols, out)]
        return cols
    def rows(s, P, sg):
        """P: (N,3) floats; sg: +-1 array. Returns matrix R and f with slack = f - L - R x."""
        U, V, T = P.T; sg = np.broadcast_to(np.asarray(sg, float), U.shape)
        return np.array(s.columns(U, V, T, sg)).T, (U ** s.p + V ** s.p + T ** s.p) / 3
    def jets(s, P, sg, conv=float):
        """Values, gradients, Hessians of every column and of f. dtype object if conv is not float."""
        P = np.asarray(P); one = conv(1); z = conv(0)
        X = [Jet.var(P[:, i].copy(), i, z, one) for i in range(3)]; sg = np.array([conv(int(g)) for g in sg], dtype=P.dtype)
        C = s.columns(*X, sg); third = one / 3
        N = len(P); nv = s.nv; dt = P.dtype
        Rv = np.empty((N, nv), dt); Rg = np.empty((N, 3, nv), dt); Rh = np.empty((N, 3, 3, nv), dt)
        for c, J in enumerate(C):
            Rv[:, c] = J.v
            for i in range(3):
                Rg[:, i, c] = J.g[i]
                for j in range(3): Rh[:, i, j, c] = J.h[i][j]
        p = s.p; p = int(p) if float(p).is_integer() else conv(p) if conv is not float else p
        fv = sum(P[:, i] ** p for i in range(3)) * third
        fg = np.empty((N, 3), dt); fh = np.empty((N, 3, 3), dt); fh[...] = z
        for i in range(3):
            fg[:, i] = P[:, i] ** (p - 1) * p * third; fh[:, i, i] = P[:, i] ** (p - 2) * p * (p - 1) * third
        return (Rv, Rg, Rh), (fv, fg, fh)
    def unpack(s, x):
        out = []
        for k in range(s.K + 1):
            q = s.q[k]; A = np.zeros((q, q), dtype=np.asarray(x).dtype); i, j = s.idx[k]; A[i, j] = x[s.off[k]:s.off[k + 1]]; A[j, i] = A[i, j]; out.append(A)
        return out

def null_vectors(M, O, w):
    """Forced kernel vectors of A_k: sum_y w_y phi_k(z,y) Y_k(y_perp) for z in each orbit. Returns list over k of arrays (rows)."""
    X = np.vstack(O); W = np.concatenate([np.full(len(o), wi / len(o)) for o, wi in zip(O, w)]); res = []
    for k in range(M.K + 1):
        N = []
        for z in (O[0][0], O[1][0]):
            u = X @ z; u[abs(u) < 1e-12] = 0; S = np.where(u < 0, -1., 1.); Y = X * S[:, None]; U = np.minimum(abs(u), 1); t = Y @ Y.T
            a, b = np.meshgrid(U, U, indexing='ij'); Qk = M.Q(a.ravel(), b.ravel(), t.ravel())[k].reshape(len(X), -1)
            F = np.array(M.phi(k, U)) * W        # q x n
            H = F @ Qk @ F.T                      # Gram of the averaged vectors
            l, B = np.linalg.eigh(H)
            for a_, b_ in zip(l, B.T):
                if a_ > 1e-13: N.append(b_ * np.sqrt(a_))
        res.append(np.array(N).reshape(-1, M.q[k]))
    return res
