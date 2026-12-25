"""Tests of the verifier: tampering must be rejected; the exact slack polynomial must agree with a raw-vector evaluation."""
import json, copy, sys, numpy as np
import verify_exact_cert as v
from flint import fmpq
R = {3: (fmpq(79, 100), fmpq(80, 100)), 7: (fmpq(17, 10), fmpq(18, 10)), 6: (fmpq(24, 10), fmpq(25, 10))}
def zon(m, k, c):
    if m == 3: return np.cos(k * np.arccos(np.clip(c, -1, 1)))
    a = (m - 3) / 2; P = [np.ones_like(c), c]
    for j in range(1, k): P.append(((2 * j + 2 * a) * c * P[j] - j * P[j - 1]) / (j + 2 * a))
    return P[k]
def rejects(f):
    try: f(); return False
    except AssertionError: return True
def run(m, p):
    c = json.load(open(f"../workspace/cert_m{m}_p{p}.json")); F = v.NF(c["modulus"], R[m]); S, _ = v.build(c, F); L = v.parse(c["L"]); out = {}
    n = 1 + max(max(int(i) for i in k) for sg in S for P in S[sg] for k in P.to_dict())
    # raw vectors: rebuild the kernels in floating point from the certificate
    A = []
    for k in range(c["K"] + 1):
        q = c["degrees"][k] + 1; pv = c["kernel_pivots"][k]; fr = [j for j in range(q) if j not in pv]; f = lambda z: float(F.arb(v.parse(z)).mid()); B = np.zeros((len(fr),) * 2); it = iter(c["blocks_upper"][k])
        for a in range(len(fr)):
            for b in range(a, len(fr)): B[a, b] = B[b, a] = f(next(it))
        N = np.zeros((q, len(fr)))
        for a, j in enumerate(fr):
            N[j, a] = 1
            for r, pj in enumerate(pv): N[pj, a] = -f(c["kernels"][k][r][j])
        A.append(N @ B @ N.T)
    def K(z, x, y):
        x = np.where((x * z).sum(1) < 0, -1, 1)[:, None] * x; y = np.where((y * z).sum(1) < 0, -1, 1)[:, None] * y; a, b = (x * z).sum(1), (y * z).sum(1); xp, yp = x - a[:, None] * z, y - b[:, None] * z
        rx, ry = np.linalg.norm(xp, axis=1), np.linalg.norm(yp, axis=1); co = (xp * yp).sum(1) / (rx * ry); s = 0
        for k, M in enumerate(A):
            ph = lambda u: np.cos(np.arange(len(M))[:, None] * np.arccos(np.clip(2 * u - 1, -1, 1))) * (u if k % 2 else 1); s = s + np.einsum('in,ij,jn->n', ph(a), M, ph(b)) * (rx * ry) ** k * zon(m, k, co)
        return s
    r = np.random.default_rng(0); X = r.normal(size=(4000, 3, m)); X[2000:, :, 3:] = 0; X /= np.linalg.norm(X, axis=2)[:, :, None]; x, y, z = X[:, 0], X[:, 1], X[:, 2]; g = [(x * y).sum(1), (y * z).sum(1), (x * z).sum(1)]
    raw = sum(abs(t) ** p for t in g) / 3 - float(F.arb(L).mid()) - K(z, x, y) - K(x, y, z) - K(y, z, x)
    # the polynomial is evaluated in exact integer arithmetic (its monomial coefficients are huge, float evaluation cancels badly)
    ent = {q: [(i // n // n, i // n % n, i % n, z) for i, z in enumerate(v.IntPoly(S[q], F, n).ent) if z] for q in S}; sel = list(range(150)) + list(range(2000, 2150)); pol = []; B = 60
    out["max |monomial coefficient|"] = float(max(abs(z) for t in ent.values() for *_, z in t)) / 2.0 ** v.SH
    for i in sel:
        q = 1 if g[0][i] * g[1][i] * g[2][i] > 0 else -1; pw = []
        for t in g: a = int(round(abs(float(t[i])) * 2 ** B)); pw.append([(a ** e) << (B * (n - 1 - e)) for e in range(n)])
        pol.append(float(fmpq(sum(z * pw[0][a] * pw[1][b] * pw[2][c] for a, b, c, z in ent[q]), 1 << (v.SH + 3 * B * (n - 1)))))
    out["max |polynomial - raw vector slack| on 300 random triples"] = float(abs(raw[sel] - np.array(pol)).max()); out["min random slack (4000 triples)"] = float(raw.min())
    w = [v.parse(q) for q in c["weights"]]; vals = []
    for q in c["contacts"]:
        for t in q[:3]:
            t = v.parse(t)
            if all(not v.iszero(t - u) for u in vals): vals.append(t)
    e = fmpq(1, 10 ** 30)
    out["rejects L + 1e-30"] = rejects(lambda: v.check_configuration(c, F, L + e, w, vals))
    out["rejects weight + 1e-30"] = rejects(lambda: v.check_configuration(c, F, L, [w[0] + e, w[1] - e], vals))
    d = copy.deepcopy(c); d["blocks_upper"][1][0][0] = str(fmpq(*map(int, d["blocks_upper"][1][0][0].split("/"))) + e if "/" in d["blocks_upper"][1][0][0] else fmpq(int(d["blocks_upper"][1][0][0])) + e)
    S2, _ = v.build(d, F); out["rejects block entry + 1e-30 (contact equality)"] = rejects(lambda: v.contact_box(d["contacts"][-1], F, S2, n, d["contacts"][-1][3]))
    d = copy.deepcopy(c); d["blocks_upper"][2][0] = ["-1/1000"] + ["0"] * (F.d - 1); out["rejects indefinite block"] = rejects(lambda: v.build(d, F))
    return out
if __name__ == "__main__":
    m, p = int(sys.argv[1]), int(sys.argv[2]); o = run(m, p); print(json.dumps({f"m{m}_p{p}": o}, indent=1)); json.dump(o, open(f"../workspace/logs/test_{m}.json", "w"))
