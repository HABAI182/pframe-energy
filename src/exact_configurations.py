"""Exact computations with the three two-orbit configurations of paper/pframe_energy.tex.

Standard library only, one process, no floating point in any decision.  Numbers are elements of
Q(sqrt 3), Q(sqrt 6) or Q(alpha) with 45 alpha^4 - 30 alpha^2 + 1 = 0, stored as polynomials with
rational coefficients.  A sign is read from a 60-digit value only after the element has been found
to be nonzero exactly.

run() returns a list of (name, passed, detail) and the dictionary of the facts used in the paper.
"""
from decimal import Decimal, getcontext
from fractions import Fraction as Q
from itertools import product

getcontext().prec = 80


# ---------------------------------------------------------------- number fields

class Field:
    """Q[x]/(f) with f monic, given by the coefficients of x^d = sum red[i] x^i, and a real root."""

    def __init__(self, red, root, name):
        self.red, self.d, self.name = [Q(c) for c in red], len(red), name
        self.pw = [Decimal(1)]
        for _ in range(self.d - 1):
            self.pw.append(self.pw[-1] * root)
        # check that the decimal root is a root of the defining polynomial
        top = self.pw[-1] * root
        assert abs(top - self.dec(self.red)) < Decimal(10) ** -70

    def dec(self, c):
        return sum((Decimal(x.numerator) / Decimal(x.denominator) * p for x, p in zip(c, self.pw)), Decimal(0))

    def __call__(self, *c):
        return El(self, tuple(Q(x) for x in c) + (Q(0),) * (self.d - len(c)))


class El:
    __slots__ = ("F", "c")

    def __init__(self, F, c):
        self.F, self.c = F, c

    def _w(self, o):
        return o if isinstance(o, El) else self.F(o)

    def __add__(self, o):
        return El(self.F, tuple(a + b for a, b in zip(self.c, self._w(o).c)))
    __radd__ = __add__

    def __neg__(self):
        return El(self.F, tuple(-a for a in self.c))

    def __sub__(self, o):
        return self + (-self._w(o))

    def __rsub__(self, o):
        return self._w(o) - self

    def __mul__(self, o):
        o, d = self._w(o), self.F.d
        r = [Q(0)] * (2 * d - 1)
        for i, a in enumerate(self.c):
            if a:
                for j, b in enumerate(o.c):
                    if b:
                        r[i + j] += a * b
        for k in range(2 * d - 2, d - 1, -1):
            t = r[k]
            if t:
                for i, a in enumerate(self.F.red):
                    r[k - d + i] += t * a
        return El(self.F, tuple(r[:d]))
    __rmul__ = __mul__

    def inv(self):
        """solve self * y = 1"""
        d = self.F.d
        cols = [(self * self.F(*[0] * j, 1)).c for j in range(d)]
        A = [[cols[j][i] for j in range(d)] + [Q(int(i == 0))] for i in range(d)]
        for i in range(d):
            p = next(r for r in range(i, d) if A[r][i])
            A[i], A[p] = A[p], A[i]
            t = A[i][i]
            A[i] = [x / t for x in A[i]]
            for r in range(d):
                if r != i and A[r][i]:
                    f = A[r][i]
                    A[r] = [x - f * y for x, y in zip(A[r], A[i])]
        return El(self.F, tuple(A[i][d] for i in range(d)))

    def __truediv__(self, o):
        return self * self._w(o).inv()

    def __pow__(self, n):
        r = self.F(1)
        for _ in range(n):
            r = r * self
        return r

    def __eq__(self, o):
        return self.c == self._w(o).c

    def __hash__(self):
        return hash(self.c)

    def sgn(self):
        if not any(self.c):
            return 0
        v = self.F.dec(self.c)
        assert abs(v) > Decimal(10) ** -40
        return 1 if v > 0 else -1

    def __abs__(self):
        return -self if self.sgn() < 0 else self

    def __float__(self):
        return float(self.F.dec(self.c))


K3 = Field([3, 0], Decimal(3).sqrt(), "Q(sqrt3)")
K6 = Field([6, 0], Decimal(6).sqrt(), "Q(sqrt6)")
KA = Field([Q(-1, 45), 0, Q(2, 3), 0], ((5 + 2 * Decimal(5).sqrt()) / 15).sqrt(), "Q(alpha)")
AL = KA(0, 1)
PHI = KA(Q(-3, 4), 0, Q(15, 4))
SQ5 = 2 * PHI - 1


# ---------------------------------------------------------------- configurations: Gram matrices of unit vectors

def signed(support, m):
    support = sorted(support)
    for s in product((1, -1), repeat=len(support) - 1):
        v = [0] * m
        for i, e in zip(support, (1,) + s):
            v[i] = e
        yield tuple(v)


def e7_vectors():
    fano = [{i, (i + 1) % 7, (i + 3) % 7} for i in range(7)]
    roots = [tuple(2 * (i == k) for k in range(7)) for i in range(7)]
    for l in fano:
        roots += signed(set(range(7)) - l, 7)
    return roots, [v for l in fano for v in signed(l, 7)]


def e6_vectors():
    roots = []
    for i in range(5):
        for j in range(i + 1, 5):
            for s in (1, -1):
                v = [0] * 6
                v[i], v[j] = 2, 2 * s
                roots.append(tuple(v))
    even = [s for s in product((1, -1), repeat=5) if s[0] * s[1] * s[2] * s[3] * s[4] == 1]
    roots += [s + (1,) for s in even]
    dual = [(0, 0, 0, 0, 0, 4)]
    for i in range(5):
        for s in (6, -6):
            v = [0] * 5 + [-2]
            v[i] = s
            dual.append(tuple(v))
    dual += [tuple(-3 * x for x in s) + (1,) for s in even]
    return roots, dual


def r3_vectors():
    o, z, g = KA(1), KA(0), PHI
    h = g - 1
    ico = [(z, o, g), (z, o, -g), (o, g, z), (o, -g, z), (g, z, o), (-g, z, o)]
    dod = [(o, o, o), (o, o, -o), (o, -o, o), (o, -o, -o), (z, g, h), (z, g, -h), (g, h, z), (g, -h, z),
           (h, z, g), (-h, z, g)]
    return ico, dod


def dot(v, w, d=None):
    d = d or [1] * len(v)
    return sum((x * y * k for x, y, k in zip(v, w, d)), 0 * v[0])


class Config:
    def __init__(self, key):
        self.key = key
        if key == "E7":
            self.m, self.a, (A, B) = 7, 4, e7_vectors()
            K, form, sc = K3, None, (Q(1, 4), K3(0, Q(1, 6)), Q(1, 3))
        elif key == "E6":
            self.m, self.a, (A, B) = 6, 4, e6_vectors()
            K, form, sc = K6, [1, 1, 1, 1, 1, 3], (Q(1, 8), K6(0, Q(1, 48)), Q(1, 48))
        else:
            self.m, self.a, (A, B) = 3, 6, r3_vectors()
            K, form, sc = KA, None, ((3 - PHI) * Q(1, 5), AL * (2 - PHI), Q(1, 3))
        self.K, self.vec, self.n = K, (A, B), (len(A), len(B))
        X, n1 = A + B, len(A)
        self.N = len(X)
        self.G = [[K(1) * dot(v, w, form) * sc[(i >= n1) + (j >= n1)] for j, w in enumerate(X)] for i, v in enumerate(X)]
        self.vals = sorted({abs(x) for r in self.G for x in r}, key=float)
        idx = {v: i for i, v in enumerate(self.vals)}
        self.code = [[(idx[abs(x)], x.sgn()) for x in r] for r in self.G]
        self.orb = [range(n1), range(n1, self.N)]

    def profile(self, i, j):
        """number of lines of orbit j seen from a line of orbit i, by absolute inner product; None if not constant"""
        out = set()
        for z in self.orb[i]:
            d = {}
            for x in self.orb[j]:
                c = self.code[z][x][0]
                d[c] = d.get(c, 0) + 1
            out.add(tuple(sorted(d.items())))
        return {self.vals[c]: k for c, k in out.pop()} if len(out) == 1 else None

    def mean(self, i, j, p):
        return sum((v ** p * k for v, k in self.profile(i, j).items()), self.K(0)) * Q(1, self.n[j])

    def triples(self):
        """contact triples: sorted value indices and the sign of the product"""
        c, S = self.code, set()
        for i in range(self.N):
            for j in range(i, self.N):
                a, s = c[i][j]
                for k in range(j, self.N):
                    (b, t), (e, u) = c[i][k], c[j][k]
                    S.add((tuple(sorted((a, b, e))), s * t * u))
        return S

    def multiplicity(self, T):
        """number of pairs (x, y) with (x, y, z) in the class T, for the first line z of each orbit"""
        c, out = self.code, []
        for z in (0, self.n[0]):
            out.append(sum((tuple(sorted((c[x][y][0], c[x][z][0], c[y][z][0]))), c[x][y][1] * c[x][z][1] * c[y][z][1]) == T
                           for x in range(self.N) for y in range(self.N)))
        return tuple(out)


def moment(m, n):
    """integral of x_1^n over the unit sphere of R^m, n even"""
    r = Q(1)
    for i in range(n // 2):
        r *= Q(2 * i + 1, m + 2 * i)
    return r


def optimum(C, p):
    A, B, c = C.mean(0, 0, p), C.mean(1, 1, p), C.mean(0, 1, p)
    D = A + B - 2 * c
    return (A * B - c * c) / D, (B - c) / D


# ---------------------------------------------------------------- R^3: sets of lines with contact triples only

def r3_cliques(C):
    """For every possible inner product c of two different lines: the lines compatible with both, and the maximal sets of
    pairwise compatible ones, each compared with the configuration."""
    K, T = C.K, C.triples()
    val = [v for v in C.vals if v != 1]
    ix = {v: (i, 1) for i, v in enumerate(C.vals)}
    ix.update({-v: (i, -1) for v, (i, _) in list(ix.items())})
    sgnd = [v for v in val] + [-v for v in val]
    key = lambda x, y, z: (tuple(sorted((x[0], y[0], z[0]))), x[1] * y[1] * z[1])
    out, one = [], ix[K(1)]
    for c in val:
        D, cand = (1 - c * c).inv(), []
        for a in val:
            for b in sgnd:
                if key(ix[c], ix[a], ix[b]) in T:
                    rho = 1 - (a * a + b * b - 2 * c * a * b) * D
                    s = rho.sgn()
                    assert s >= 0
                    cand += [(a, b, e, rho) for e in ((1, -1) if s else (0,))]
        m = len(cand)
        adj = [[None] * m for _ in range(m)]
        for i in range(m):
            a, b, e, r = cand[i]
            for j in range(i):
                a2, b2, e2, r2 = cand[j]
                g, pr = (a * a2 + b * b2 - c * (a * b2 + a2 * b)) * D, r * r2
                hit = [d for d in sgnd if (d - g) * (d - g) == pr and (d - g).sgn() == e * e2 * (pr.sgn())]
                assert len(hit) <= 1
                if hit and key(ix[a], ix[a2], ix[hit[0]]) in T and key(ix[b], ix[b2], ix[hit[0]]) in T:
                    adj[i][j] = adj[j][i] = ix[hit[0]]
        nb, cl = [{j for j in range(m) if adj[i][j]} for i in range(m)], []

        def bk(R, P, X):
            if not P and not X:
                cl.append(R)
                return
            u = max(P | X, key=lambda u: len(nb[u] & P))
            for v in sorted(P - nb[u]):
                bk(R + [v], P & nb[v], X & nb[v])
                P, X = P - {v}, X | {v}
        bk([], set(range(m)), set())
        iso = []
        for R in cl:
            S = [[one, ix[c]] + [ix[cand[r][0]] for r in R], [ix[c], one] + [ix[cand[r][1]] for r in R]]
            S += [[ix[cand[r][0]], ix[cand[r][1]]] + [one if x == r else adj[r][x] for x in R] for r in R]
            iso.append((len(S), isometric(S, C.code)))
        out.append((c, m, iso))
    return out


def isometric(S, N):
    """is the signed Gram matrix S that of a subset of the lines of N, after changing signs of vectors?  (backtracking)"""
    asg, sg = [], []

    def rec(i):
        if i == len(S):
            return True
        for j in range(len(N)):
            if j not in asg:
                for e in ((1, -1) if i else (1,)):
                    if all(S[i][k] == (N[j][asg[k]][0], e * sg[k] * N[j][asg[k]][1]) for k in range(i)):
                        asg.append(j)
                        sg.append(e)
                        if rec(i + 1):
                            return True
                        asg.pop()
                        sg.pop()
        return False
    return rec(0)


# ---------------------------------------------------------------- all checks

NAMES = {"E7": ["0", "1/3", "1/2", "x", "1"], "E6": ["0", "1/4", "1/2", "x", "1"], "R3": ["b", "1/3", "k", "l", "a", "1"]}


def run():
    out, facts = [], {}
    ok = lambda name, c, detail="": out.append((name, bool(c), str(detail)))
    C = {k: Config(k) for k in ("E7", "R3", "E6")}
    x7, x6 = K3(0, Q(1, 3)), K6(0, Q(1, 4))
    ok("values of the inner products", C["E7"].vals == [0, Q(1, 3), Q(1, 2), x7, 1] and C["E6"].vals == [0, Q(1, 4), Q(1, 2), x6, 1]
       and x7 * x7 == Q(1, 3) and x6 * x6 == Q(3, 8))
    beta, l = AL * (2 - PHI) * (PHI - 1), SQ5 * Q(1, 3)
    ok("values of the inner products in R^3", C["R3"].vals == [beta, Q(1, 3), SQ5 * Q(1, 5), l, AL, 1] and SQ5 * SQ5 == 5
       and AL * AL == (5 + 2 * SQ5) * Q(1, 15) and beta * beta == (5 - 2 * SQ5) * Q(1, 15) and 45 * AL ** 4 - 30 * AL ** 2 + 1 == 0)
    prof = {"E7": ({K3(1): 1, K3(Q(1, 2)): 32, K3(0): 30}, {x7: 12, K3(0): 16}, {x7: 27, K3(0): 36}, {K3(1): 1, K3(Q(1, 3)): 27}),
            "E6": ({K6(1): 1, K6(Q(1, 2)): 20, K6(0): 15}, {x6: 12, K6(0): 15}, {x6: 16, K6(0): 20},
                   {K6(1): 1, K6(Q(1, 4)): 16, K6(Q(1, 2)): 10}),
            "R3": ({KA(1): 1, SQ5 * Q(1, 5): 5}, {AL: 5, beta: 5}, {AL: 3, beta: 3}, {KA(1): 1, KA(Q(1, 3)): 6, l: 3})}
    for k, c in C.items():
        ok(f"{k}: sizes and profiles", [c.profile(i, j) for i in (0, 1) for j in (0, 1)] == list(prof[k]), c.n)
        w0 = {"E7": Q(8, 11), "R3": Q(5, 14), "E6": Q(3, 5)}[k]
        des = lambda w, n: [w * c.mean(i, 0, n) + (1 - w) * c.mean(i, 1, n) for i in (0, 1)] == [moment(c.m, n)] * 2
        low = [n for n in (2, 4, 6) if all(c.mean(i, j, n) == moment(c.m, n) for i in (0, 1) for j in (0, 1))]
        ok(f"{k}: design weights and degrees", all(des(w0, n) for n in range(2, c.a + 3, 2)) and not des(w0, c.a + 4)
           and low == ([2, 4]), low)
        T = c.triples()
        facts["triples", k] = {(tuple(NAMES[k][i] for i in t), s) for t, s in T}
        ok(f"{k}: number of contact triples", len(T) == {"E7": 20, "R3": 24, "E6": 21}[k], len(T))
    skip = {"E7": ((2, 2, 2), (1, 1, 1)), "R3": ((2, 2, 2), (1, 1, 1)), "E6": ((2, 2, 2), (1, 1, 1))}
    mult = {k: tuple(C[k].multiplicity((t, 1)) for t in v) for k, v in skip.items()}
    facts["multiplicity"] = mult
    ok("multiplicities of the omitted classes", mult == {"E7": ((480, 0), (0, 432)), "R3": ((10, 0), (0, 6)), "E6": ((180, 0), (0, 160))}, mult)
    # midpoint constants
    E, w = optimum(C["E7"], 5)
    ok("E7, p = 5: energy (36+16 sqrt3)/2079, weight 7/11+2 sqrt3/33", E == K3(Q(36, 2079), Q(16, 2079)) and w == K3(Q(7, 11), Q(2, 33)))
    facts["E7"] = (E, w)
    E, w = optimum(C["E6"], 5)
    ok("E6, p = 5: energy (7661+2538 sqrt6)/326628, weight (5107+189 sqrt6)/9073",
       E == K6(Q(7661, 326628), Q(2538, 326628)) and w == K6(Q(5107, 9073), Q(189, 9073)))
    facts["E6"] = (E, w)
    E, w = optimum(C["R3"], 7)
    ok("R3, p = 7: energy and weight in Q(alpha)", E == KA(Q(-162950051766899, 98874621984027660), Q(-55977839235063, 3295820732800922),
       Q(807564144277293, 6591641465601844), Q(411466298097915, 3295820732800922)) and
       w == KA(-4044118226055725, 34887949365881205, 10715407207933725, -55990072102870125) * Q(1, 6591641465601844))
    facts["R3"] = (E, w)
    # facts (T1)-(T5)
    T7, T6 = facts["triples", "E7"], facts["triples", "E6"]
    ok("(T1)", not any("1/2" in t and "1/3" in t for t, _ in T7))
    ok("(T2)", all(t in (("1/3",) * 3, ("1/3", "1/3", "1")) for t, _ in T7 if t.count("1/3") >= 2))
    ok("(T3)", {(t, s) for t, s in T7 if "x" in t and "0" not in t and "1/3" not in t} == {(("1/2", "x", "x"), 1), (("x", "x", "1"), 1)})
    near = {"1/4", "1/2", "1"}
    rest = lambda t, v: [t[i] for i in range(3) if i != t.index(v)]
    ok("(T4)", all((lambda r: (r[0] in near) == (r[1] in near))(rest(t, "1/4")) for t, _ in T6 if "1/4" in t))
    ok("(T5)", all(s == (-1) ** t.count("1/2") for t, s in T6 if "1/4" in t and set(t) <= {"1/4", "1/2"}))
    ok("(T4'): unequal nonzero entries next to 1/4", {tuple(sorted(rest(t, "1/4"))) for t, _ in T6 if "1/4" in t and "0" not in t
       and len(set(rest(t, "1/4"))) == 2} == {("1/2", "1/4"), ("1", "1/4")})
    # R^3
    cl = r3_cliques(C["R3"])
    facts["cliques"] = [(NAMES["R3"][C["R3"].vals.index(c)], m, len(i)) for c, m, i in cl]
    ok("R3: every maximal compatible set is the 16-line configuration", all(i == [(16, True)] * len(i) and i for _, _, i in cl), facts["cliques"])
    c = C["R3"].code
    N1 = [[int(c[i][j][0] == 4) for j in range(6, 16)] for i in range(6)]
    P = [[int(c[i][j][0] == 3) for j in range(6, 16)] for i in range(6, 16)]
    mm = lambda A, B: [[sum(x * y for x, y in zip(r, col)) for col in zip(*B)] for r in A]
    tr = lambda A: [list(r) for r in zip(*A)]
    ok("R3: N N^t = 3 I + 2 J", mm(N1, tr(N1)) == [[3 * (i == j) + 2 for j in range(6)] for i in range(6)])
    P2 = mm(P, P)
    ok("R3: Petersen graph, P^2 + P = 2 I + J", all(P2[i][j] + P[i][j] == 2 * (i == j) + 1 for i in range(10) for j in range(10)))
    NP = mm(N1, P)
    ok("R3: N P = N + 2 (J - N) - ... on zero-sum vectors", all(NP[i][j] - N1[i][j] == NP[0][0] - N1[0][0] for i in range(6) for j in range(10)))
    return out, facts


if __name__ == "__main__":
    import time
    t0 = time.time()
    res, facts = run()
    for name, good, detail in res:
        print("PASS  " if good else "FAIL  ", name, detail)
    for k in ("E7", "R3", "E6"):
        print(k, sorted(facts["triples", k]), [float(x) for x in facts[k]])
    print(f"{time.time() - t0:.1f}s")
