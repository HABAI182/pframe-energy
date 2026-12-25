"""Consistency check of paper/pframe_energy.tex, README.md and CITATION.cff against the files of the three repositories.

Standard library only, one process; no Lean, Rust or verification program is started, files are only read.
The two companion repositories are expected in ../pframe_r3_p7 and ../pframe_intervals (options --r3, --intervals).
Exact statements are recomputed by exact_configurations.py.  The same checks are run on damaged copies of the texts, and
each damaged copy must be rejected.
Options: --json FILE writes the results, --no-self-test leaves out the damaged copies.
"""
import argparse, functools, hashlib, json, math, pathlib, re, sys
from fractions import Fraction as Q

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import exact_configurations as xc

ROOT = pathlib.Path(__file__).resolve().parent.parent
CASES = ("E7", "R3", "E6")
JSONS = {"E7": "e7_4_6", "R3": "r3_6_8", "E6": "e6_4_6"}
FORBIDDEN = [r"\bAI\b", r"\bLLMs?\b", r"\bGPT", r"\bclaude\b", r"\bgemini\b", r"\banthropic\b", r"\bopenai\b", r"\bcopilot\b",
    r"\bchatbots?\b", r"language models?\b", r"artificial intelligence", r"machine learning", r"neural", r"\bagents?\b", r"\bagentic\b",
    r"\bprompts?\b", r"\bpipelines?\b", r"\bbenchmarks?\b", r"\bduet\b", r"\bchannels?\b", r"\breferees?\b", r"\bhostile\b", r"\bsprint\b",
    r"\bautomath\b", r"groundbreaking", r"breakthrough", r"revolutionary", r"unprecedented", r"remarkabl[ey]", r"stunning", r"spectacular",
    r"state[- ]of[- ]the[- ]art", r"game[- ]chang", r"world[- ]first", r"first[- ]ever", r"\bamazing", r"\bincredibl", r"\bextraordinar",
    r"\bastonish", r"\bmonumental", r"\bseminal", r"\bhistoric\b", r"\bcutting[- ]edge", r"\bparadigm",
    r"clos(?:e|es|ed|ing)\s+(?:the\s+)?Table"]
PLACEHOLDERS = ["TODO", "TBD", "FIXME", "PLACEHOLDER", "[AUTHOR", "[EMAIL", "[CITATION", "[DOI", "[AFFILIATION", "[LICENSE", "[DATE",
                "[REPOSITORY", "??", "XXX"]
PACKAGES = {"amsmath", "amssymb", "amsthm", "mathtools", "booktabs", "hyperref", "geometry", "microtype", "enumitem"}
EMAIL, ORCID = "hebailian@zju.edu.cn", "0009-0001-2804-6161"
REPOS = ["https://github.com/HABAI182/" + n for n in ("pframe-energy", "pframe-r3-p7", "pframe-intervals")]
BIB = ["BachocVallentin2008", "BallingerEtAl2009", "BenedettoFickus2003", "BGMPV2021", "BGMPV2022", "CohnKumar2007", "CohnWoo2012",
       "DelsarteGoethalsSeidel1977", "EhlerOkoudjou2012", "Park2026", "Riley2026"]
SOURCES = ["pfcore.py", "pfcert.py", "exact_checks.py", "make_baseline.py", "build_cells.py", "export_bb.py", "verify_core.py",
           "bb/main.rs", "bb/bb.exe"]
DECL = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|public|nonrec)\s+)*"
                  r"(?:theorem|lemma|def|abbrev|structure|inductive)\s+([^\s:({\[]+)", re.M)


class Report:
    def __init__(self):
        self.items = []

    def __call__(self, name, ok, detail=""):
        self.items.append({"check": name, "ok": bool(ok), "detail": str(detail)[:600]})

    @property
    def failures(self):
        return [i for i in self.items if not i["ok"]]


def read(p):
    return pathlib.Path(p).read_text(encoding="utf-8")


def sha(p):
    return hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()


def strip_comments(t):
    return re.sub(r"(?<!\\)%.*", "", t)


def group(n):
    return f"{n:,}"


# ---------------------------------------------------------------- facts on disk

def lean_library(root, name):
    """modules -> number of lines, and declared names with and without namespaces"""
    mods, decls, text = {}, set(), {}
    for f in [root / f"{name}.lean"] + sorted((root / name).rglob("*.lean")):
        m, t = ".".join(f.relative_to(root).with_suffix("").parts), read(f)
        mods[m], text[m] = len(t.splitlines()), t
        ns = re.findall(r"^namespace (\S+)", t, re.M)
        for d in DECL.findall(t):
            decls |= {d} | {f"{n}.{d}" for n in ns}
    return mods, decls, text


def disk_facts(rep, r3, iv):
    F = {}
    # Lean libraries
    e, de, te = lean_library(ROOT, "PFrameEnergy")
    r, dr, tr = lean_library(r3, "PFrameR3P7")
    F["decls"], F["mods"] = de | dr, {**e, **r}
    e6 = [m for m in e if m.startswith("PFrameEnergy.E6Dim6P5")]
    ex = ["PFrameEnergy.Export"]
    e7 = [m for m in e if m not in e6 + ex]
    rr = [m for m in r if m != "PFrameR3P7.Export"]
    lines = lambda ms: sum(F["mods"][m] for m in ms)
    F["parts"] = [(len(ms), lines(ms)) for ms in (e7, e6, ex, rr, ["PFrameR3P7.Export"])]
    F["libs"] = [(len(e), sum(e.values())), (len(r), sum(r.values()))]
    F["total"] = (len(e) + len(r), sum(e.values()) + sum(r.values()))
    bad = [m for m, t in {**te, **tr}.items() if re.search(r"\b(?:sorry|admit|native_decide)\b|^\s*axiom\b", t, re.M)]
    rep(f"no sorry, admit, native_decide or axiom in the {F['total'][0]} Lean files", not bad, bad)
    shards = [len([m for m in ms if re.search(r"Certs\.Shard\d+$", m)]) for ms in (e7, e6, rr)]
    F["shards"] = shards
    rep("48, 48 and 40 certificate modules", shards == [48, 48, 40], shards)
    rep("toolchain and Mathlib version", all(read(p / "lean-toolchain").strip() == "leanprover/lean4:v4.36.0" and
        re.search(r'name = "mathlib"\s+scope = "[^"]*"\s+rev = "v4\.36\.0"', read(p / "lakefile.toml")) for p in (ROOT, r3)))
    st = [ROOT / "PFrameEnergy/Statement.lean", ROOT / "PFrameEnergy/E6Dim6P5/Statement.lean", r3 / "PFrameR3P7/Statement.lean"]
    F["statements"] = {n: sha(p) for n, p in zip(("PFrameEnergy/Statement.lean", "PFrameEnergy/E6Dim6P5/Statement.lean", "PFrameR3P7/Statement.lean"), st)}
    F["sources"] = {s: sha(iv / "src" / s) for s in SOURCES}
    # exact configurations
    res, facts = xc.run()
    for name, ok, detail in res:
        rep("exact: " + name, ok, detail)
    F["facts"] = facts
    # constants of the Lean statements
    q = lambda *g: tuple(Q(x) for x in g)
    t = read(st[0])
    m = re.search(r"E7_p5_bound : ℝ := \((\d+) \+ (\d+) \* √3\) / (\d+)", t)
    rep("Lean constant E7_p5_bound equals E(5)", m and facts["E7"][0].c == (Q(int(m[1]), int(m[3])), Q(int(m[2]), int(m[3]))), m and m[0])
    m = re.search(r"E6_p5_bound : ℝ := \((\d+) \+ (\d+) \* √6\) / (\d+)", read(st[1]))
    rep("Lean constant E6_p5_bound equals E(5)", m and facts["E6"][0].c == (Q(int(m[1]), int(m[3])), Q(int(m[2]), int(m[3]))), m and m[0])
    m = re.search(r"IcosaDodeca_p7_bound : ℝ :=(.*?)\n\s*\n", read(st[2]), re.S)
    c = [Q(int(s + a), int(b)) for s, a, b in re.findall(r"([+-]?)\s*(\d+) / (\d+)", m[1])]
    rep("Lean constant IcosaDodeca_p7_bound equals E(7)", tuple(c) == facts["R3"][0].c, c)
    rep("Lean definition of alpha", "icosaDodecaAlpha : ℝ := √((5 + 2 * √5) / 15)" in read(st[2]))
    # orbit masses in the Lean definitions
    x = te["PFrameEnergy.Export"]
    rep("Lean weights at p = 5 (Export)", "(7 / 11 + 2 * √3 / 33) / 63" in x and "(4 / 11 - 2 * √3 / 33) / 28" in x and
        "(5107 + 189 * √6) / 9073 / 36" in x and "(3966 - 189 * √6) / 9073 / 27" in x and
        facts["E7"][1].c == (Q(7, 11), Q(2, 33)) and facts["E6"][1].c == (Q(5107, 9073), Q(189, 9073)) and (1 - facts["E6"][1]).c == (Q(3966, 9073), Q(-189, 9073)))
    ico = re.search(r"def icoMass : ℝ :=(.*?)\n\s*\n", "\n\n".join(tr.values()), re.S)
    num = [int(s + a) for s, a in re.findall(r"([+-]?)\s*(\d{6,})", ico[1])] if ico else []
    w = facts["R3"][1].c
    rep("Lean weight icoMass equals w_1(7)", ico and set(num) >= {int(v * 6591641465601844) for v in w}, num)
    # interval results
    F["iv"], F["neg"] = {}, {}
    n1, n2 = json.loads(read(iv / "workspace/negative_controls.json")), json.loads(read(iv / "workspace/e6_negative_controls.json"))
    F["neg"] = {"E7": n1["E7"], "R3": n1["R3"], "E6": n2["E6"]}
    for k in CASES:
        d = json.loads(read(iv / "workspace" / f"{JSONS[k]}_verified.json"))
        b = json.loads(read(iv / "workspace" / f"{JSONS[k]}_block_margins.json"))
        d["eigen"] = b["overall"]
        F["iv"][k] = d
        s3 = d["stage3"]
        rep(f"{k}: verified, no unresolved box, box counts add up", d["verified"] is True and all(s["verified"] and s["unresolved"] == 0 for s in s3)
            and sum(s["boxes"] for s in s3) == d["total_boxes"] and len(s3) == len(d["cells"]) and d["three_dimensional_problems"] == 26 * len(s3))
        ends = [tuple(map(Q, c[:2])) for c in d["cells"]]
        a = 6 if k == "R3" else 4
        rep(f"{k}: the {len(ends)} cells cover [{a}, {a + 2}]", ends[0][0] == a and ends[-1][1] == a + 2 and all(u[1] == v[0] for u, v in zip(ends, ends[1:])))
        rep(f"{k}: all blocks positive on all cells", all(all(s["pd"]) for s in d["stage2"]) and d["eigen"] > 0)
        rec = {pathlib.PurePath(n.replace("\\", "/")).name: h for n, h in d["sha256"].items()}
        rep(f"{k}: source digests recorded by the run agree with the files on disk", all(rec.get(s.split("/")[-1]) == h for s, h in F["sources"].items()), sorted(rec))
        n = F["neg"][k]
        rep(f"{k}: control runs complete", n["all_ok"] and n["damaged_total"] == n["damaged_rejected"] and n["undamaged_total"] == n["undamaged_accepted"]
            and len(n["taylor_model_controls"]) + len(n["engine_and_input_controls"]) + len(n["refusal_controls"]) == n["damaged_total"])
    check_formulas(rep, F)
    return F


# ---------------------------------------------------------------- mathematics

def abc(k, p):
    if k == "E7":
        return (1 + 32 * 2 ** -p) / 63, (1 + 27 * 3 ** -p) / 28, 3 / 7 * 3 ** (-p / 2)
    if k == "E6":
        return (1 + 20 * 2 ** -p) / 36, (1 + 16 * 4 ** -p + 10 * 2 ** -p) / 27, 4 / 9 * (3 / 8) ** (p / 2)
    s = math.sqrt(5)
    return (1 + 5 * 5 ** (-p / 2)) / 6, (1 + 6 * 3 ** -p + 3 * (s / 3) ** p) / 10, (((5 + 2 * s) / 15) ** (p / 2) + ((5 - 2 * s) / 15) ** (p / 2)) / 2


W0 = {"E7": Q(8, 11), "R3": Q(5, 14), "E6": Q(3, 5)}


def gegenbauer_expansion(m, e):
    """coefficients c_n of t^e = sum c_n P_n(t), P_n(1) = 1, for the sphere in R^m"""
    P = [[Q(1)], [Q(0), Q(1)]]
    for n in range(1, e):       # (n + m - 2) P_(n+1) = (2n + m - 2) t P_n - n P_(n-1)
        a = [Q(0)] + [Q(2 * n + m - 2, n + m - 2) * x for x in P[n]]
        for i, x in enumerate(P[n - 1]):
            a[i] -= Q(n, n + m - 2) * x
        P.append(a)
    rest, c = [Q(0)] * e + [Q(1)], {}
    for n in range(e, -1, -1):
        f = rest[n] / P[n][n]
        for i, x in enumerate(P[n]):
            rest[i] -= f * x
        if f:
            c[n] = f
    return c


def check_formulas(rep, F):
    confs = {k: xc.Config(k) for k in CASES}
    for k in CASES:
        C, a = confs[k], 6 if k == "R3" else 4
        prof = [[C.profile(i, j) for j in (0, 1)] for i in (0, 1)]
        avg = lambda f, i, j: sum(n * f(float(v)) for v, n in prof[i][j].items()) / C.n[j]
        P = [a + x for x in (0.01, 0.4, 1.0, 1.55, 1.99)]
        ok1 = all(abs(x - avg(lambda t: t ** p if t else 0.0, i, j)) < 1e-14 for p in P for x, (i, j) in zip(abc(k, p), ((0, 0), (1, 1), (0, 1))))
        rep(f"{k}: closed forms of A, B, C agree with the inner products", ok1)
        ok2 = ok3 = True
        w0, sig = float(W0[k]), lambda n: float(xc.moment(C.m, n))
        for p in P:
            q, r = p - a, a + 2 - p
            G = lambda t: (t ** p - r / 2 * t ** a - q / 2 * t ** (a + 2)) / (q * r) if t else 0.0
            pm = [[avg(G, i, j) for j in (0, 1)] for i in (0, 1)]
            pw = [pm[i][0] * w0 + pm[i][1] * (1 - w0) for i in (0, 1)]
            epw, epe = pw[0] - pw[1], pm[0][0] + pm[1][1] - 2 * pm[0][1]
            kap = lambda n: (lambda x: x[0] + x[1] - 2 * x[2])(abc(k, n))
            w = w0 - (q * r * epw / ((r * kap(a) + q * kap(a + 2)) / 2 + q * r * epe) if k == "R3" else r * epw / (kap(a + 2) / 2 + r * epe))
            A, B, c = abc(k, p)
            D = A + B - 2 * c
            Et = w0 * pw[0] + (1 - w0) * pw[1] + (w - w0) * epw
            ok2 &= abs(w - (B - c) / D) < 1e-8 and abs((A * B - c * c) / D - (r / 2 * sig(a) + q / 2 * sig(a + 2) + q * r * Et)) < 1e-12
            ok3 &= A > c and B > c and 0 < w < 1
        rep(f"{k}: cancelled formulas for w_1 and E agree with the closed forms", ok2)
        rep(f"{k}: A > C, B > C, 0 < w_1 < 1 at sample exponents", ok3)
        lo, hi = F["iv"][k]["margins"]["w1_range"]
        rep(f"{k}: recorded range of w_1 contains the closed form", all(lo <= (B - c) / (A + B - 2 * c) <= hi for A, B, c in (abc(k, a + i / 50) for i in range(1, 100))))
    # simplex formula for G_p, by the midpoint rule
    n, p, t = 60, 5.3, 0.4
    s = sum(t ** (4 * (1 - x - y) + 6 * x + p * y) for i in range(n) for j in range(n - i) for x, y in
            ([((i + 1 / 3) / n, (j + 1 / 3) / n)] + ([((i + 2 / 3) / n, (j + 2 / 3) / n)] if i + j < n - 1 else []))) / (2 * n * n)
    G = (t ** p - 0.35 * t ** 4 - 0.65 * t ** 6) / (1.3 * 0.7)
    rep("integral representation of G_p", abs(G + math.log(t) ** 2 * s) < 1e-5, G + math.log(t) ** 2 * s)
    F["expansions"] = {(m, e): gegenbauer_expansion(m, e) for m, e in ((7, 4), (7, 6), (6, 4), (6, 6), (3, 6), (3, 8))}
    for k, m in (("E7", 7), ("R3", 3), ("E6", 6)):
        for d in F["iv"][k]["exact"].values():
            rep(f"{k}: two-point coefficients in the record", all({int(n): Q(c) for n, c in v.items() if Q(c)} == F["expansions"][m, int(e[2:])]
                for e, v in d["two_point_coefficients"].items()))
    # inequality in Step 4 for E6, exactly
    ok, F["f"] = True, {}
    for n in range(2, 7):
        b, t = Q(n - 1, 16), Q(n + 3, 4)
        f = 16 * t * t / n + (20 - 10 * b) * n * n / (t * t)
        F["f"][n] = f
        ok &= all((36 + 27 * r) * (1 - b + b / r) <= Q(601, 10) + Q(137, 10) * b < f for r in (Q(770, 1000), Q(889, 1000)))
        ok &= 36 + 27 * Q(889, 1000) <= Q(601, 10) and 27 + 36 / Q(770, 1000) <= Q(738, 10)
    rep("E6: the inequality of Step 4 fails for n = 2, ..., 6", ok, {n: float(f) for n, f in F["f"].items()})
    for k, (lo, hi), c in (("E7", (Q(714, 1000), Q(844, 1000)), Q(63, 28)), ("E6", (Q(770, 1000), Q(889, 1000)), Q(36, 27))):
        a, b = (Q(x) for x in F["iv"][k]["margins"]["w1_range"])
        rep(f"{k}: range of rho follows from the range of w_1", lo <= c * (1 / b - 1) and c * (1 / a - 1) <= hi, (float(c * (1 / b - 1)), float(c * (1 / a - 1))))
    rep("E6: 3 rho is not an integer, rho is not 11/27; E7: rho < 1", 2 < 3 * Q(770, 1000) and 3 * Q(889, 1000) < 3 and Q(11, 27) < Q(770, 1000))


# ---------------------------------------------------------------- text helpers

def table(tex, label):
    """rows of the tabular following \\label{label}, as lists of cells without dollar signs"""
    m = re.search(r"\\label\{" + re.escape(label) + r"\}.*?\\begin\{tabular\}(.*?)\\end\{tabular\}", tex, re.S)
    out = []
    for line in (m[1] if m else "").split("\n"):
        line = re.sub(r"\\\\(\[[^\]]*\])?\s*$", "", line.strip())
        if "&" in line:
            out.append([c.replace("$", "").replace("{,}", "").strip() for c in line.split("&")])
    return out


def row(rows, label):
    hit = [r[1:] for r in rows if r[0] == label]
    return hit[0] if len(hit) == 1 else None


def number(s):
    m = re.fullmatch(r"(-?\d+(?:\.\d+)?)(?:\\cdot10\^\{(-?\d+)\})?", s or "")
    return Q(m[1]) * Q(10) ** int(m[2] or 0) if m else None


def rounded(s, v, up):
    """printed number s is v rounded in the safe direction, off by at most four per cent"""
    x, v = number(s), Q(v)
    return x is not None and (v <= x <= v * Q(104, 100) if up else v * Q(96, 100) <= x <= v)


def frac(v, cmd="\\tfrac"):
    n, d = str(v.numerator), str(v.denominator)
    return cmd + (n if len(n) == 1 else "{%s}" % n) + (d if len(d) == 1 else "{%s}" % d)


FORMULAS = [r"A=\frac{1+32\cdot2^{-p}}{63},\qquad B=\frac{1+27\cdot3^{-p}}{28},\qquad C=\frac{3}{7}\,3^{-p/2}.",
            r"A=\frac{1+5\cdot5^{-p/2}}{6},\qquad B=\frac{1+6\cdot3^{-p}+3(\sqrt5/3)^p}{10},\qquad C=\frac{\alpha^p+\beta^p}{2}.",
            r"A=\frac{1+20\cdot2^{-p}}{36},\qquad B=\frac{1+16\cdot4^{-p}+10\cdot2^{-p}}{27},\qquad C=\frac49\Bigl(\frac38\Bigr)^{p/2}.",
            r"E_7(p)\coloneqq\frac{AB-C^2}{A+B-2C}", r"w_1(p)=\frac{B-C}{A+B-2C}\in(0,1)",
            r"$A(p)$ & $\frac1{63}(1+32\cdot2^{-p})$ & $\frac16(1+5\cdot5^{-p/2})$ & $\frac1{36}(1+20\cdot2^{-p})$",
            r"$B(p)$ & $\frac1{28}(1+27\cdot3^{-p})$ & $\frac1{10}(1+6\cdot3^{-p}+3(\sqrt5/3)^p)$ & $\frac1{27}(1+16\cdot4^{-p}+10\cdot2^{-p})$",
            r"$C(p)$ & $\frac37\,3^{-p/2}$ & $\frac12(\alpha^p+\beta^p)$ & $\frac49(3/8)^{p/2}$", r"E_3(p)\coloneqq(AB-C^2)/(A+B-2C)", r"E_6(p)\coloneqq(AB-C^2)/(A+B-2C)",
            r"\alpha^2=\frac{5+2\sqrt5}{15}$, $\beta^2=\frac{5-2\sqrt5}{15}", r"45\alpha^4-30\alpha^2+1=0"]
MD_FORMULAS = ["`(1 + 32*2^(-p))/63` | `(1 + 27*3^(-p))/28` | `(3/7)*3^(-p/2)`",
               "`(1 + 5*5^(-p/2))/6` | `(1 + 6*3^(-p) + 3*(sqrt(5)/3)^p)/10` | `(alpha^p + beta^p)/2`",
               "`(1 + 20*2^(-p))/36` | `(1 + 16*4^(-p) + 10*2^(-p))/27` | `(4/9)*(3/8)^(p/2)`",
               "`E(p) = (A B - C^2) / (A + B - 2 C)`", "`w_1(p) = (B - C) / (A + B - 2 C)`"]


# ---------------------------------------------------------------- checks of the texts

def check_math_text(rep, tex, readme, F):
    X = F["facts"]
    rep("paper: closed formulas for A, B, C, E, w_1", all(f in tex for f in FORMULAS), [f for f in FORMULAS if f not in tex])
    rep("README: closed formulas", all(f in readme for f in MD_FORMULAS), [f for f in MD_FORMULAS if f not in readme])
    dec = lambda v: "0." + f"{v:.15f}"[2:12]
    (e7, w7), (e6, w6), (e3, w3) = X["E7"], X["E6"], X["R3"]
    want = [r"\frac{36+16\sqrt3}{2079}", r"\frac7{11}+\frac{2\sqrt3}{33}", r"\frac{7661+2538\sqrt6}{326628}", r"\frac{5107+189\sqrt6}{9073}"]
    exact = e7 == xc.K3(Q(36, 2079), Q(16, 2079)) and w7 == xc.K3(Q(7, 11), Q(2, 33)) and e6 == xc.K6(Q(7661, 326628), Q(2538, 326628)) and w6 == xc.K6(Q(5107, 9073), Q(189, 9073))
    rep("paper: midpoint constants in Q(sqrt3), Q(sqrt6), each printed twice", exact and all(tex.count(s) == 2 for s in want), [s for s in want if tex.count(s) != 2])
    rep("paper: E_7(5) and w_1(5) in the displayed equation", r"E_7(5)=\frac{36+16\sqrt3}{2079},\qquad w_1(5)=\frac{5-2\sqrt3}{9-4\sqrt3}=" in tex
        and w7 * xc.K3(9, -4) == xc.K3(5, -2))
    got = [Q(int((s or "") + a), int(b)) for s, a, b in re.findall(r"c_\d&=(-?)\\tfrac\{(\d+)\}\{(\d+)\}", tex)]
    rep("paper: c_0, ..., c_3 equal the coefficients of E(7)", tuple(got) == e3.c, got)
    m = re.search(r"w_1\(7\)=\\tfrac\{(-?\d+)\+(\d+)\\,\\alpha\+(\d+)\\,\\alpha\^2-(\d+)\\,\\alpha\^3\}\{(\d+)\}", tex)
    rep("paper: w_1(7)", m and tuple(Q(int(a) * s, int(m[5])) for a, s in zip(m.groups()[:4], (1, 1, 1, -1))) == w3.c)
    decs = [dec(float(v)) for v in (e7, e3, e6)]
    rep("decimal values of the three minima", all(d + "\\ldots" in tex and d + "..." in readme for d in decs) and dec(float(w3)) + "\\ldots" in tex, decs)
    rep("README: exact constants", "`(36 + 16 sqrt(3))/2079" in readme and "`(7661 + 2538 sqrt(6))/326628" in readme)
    pl = [frac(W0[k] / a, "\\frac") for k, a in (("E7", 63), ("R3", 6), ("E6", 36))] + [frac((1 - W0[k]) / a, "\\frac") for k, a in (("E7", 28), ("R3", 10), ("E6", 27))]
    rep("paper: design weights per line", all(f"${pl[i]}$ and ${pl[i + 3]}$" in tex for i in range(3)), pl)
    rep("paper: design weights of the orbits", all(s in tex for s in (r"w_0=\tfrac8{11}\ (E_7+E_7^*)", r"w_0=\tfrac5{14}\ (\R^3)", r"w_0=\tfrac35\ (E_6+E_6^*)")) and
        row(table(tex, "tab:overview"), r"design weight w_0 of \cR") == ["8/11", "5/14", "3/5"])
    body = re.sub(r"\s", "", tex)
    for (mm, e), c in F["expansions"].items():
        s = f"t^{e}=" + "+".join(frac(v) + (f"P_{n}" if n else "") for n, v in sorted(c.items()))
        rep(f"paper: expansion of t^{e} in R^{mm}", s in body.replace("&=", "="), s)
    # profiles
    L = {"E7": {0: "0", Q(1, 3): r"\frac13", Q(1, 2): r"\frac12"}, "E6": {0: "0", Q(1, 4): r"\frac14", Q(1, 2): r"\frac12"}}
    names = {"E7": [("0", "0"), ("1/3", r"\frac13"), ("1/2", r"\frac12"), ("x", r"\frac1{\sqrt3}")],
             "E6": [("0", "0"), ("1/4", r"\frac14"), ("1/2", r"\frac12"), ("x", r"\sqrt{\frac38}")],
             "R3": [("b", r"\beta"), ("1/3", r"\frac13"), ("k", r"\frac1{\sqrt5}"), ("l", r"\frac{\sqrt5}3"), ("a", r"\alpha")]}
    rows, want = table(tex, "tab:profiles")[1:], []
    for k in CASES:
        C = F["conf"][k]
        for i in (0, 1):
            want.append([{f"{n} at {names[k][C.vals.index(v)][1]}" for v, n in C.profile(i, j).items() if v != 1} for j in (0, 1)])
    rep("paper: table of profiles", [[set(c.split(", ")) for c in r[2:]] for r in rows] == want)
    # contact triples
    tokens = {"1": "1", "0": "0", r"\frac12": "1/2", r"\frac13": "1/3", r"\frac14": "1/4", "x": "x", r"\iota": "k", r"\delta": "l", r"\alpha": "a", r"\beta": "b"}
    rows = table(tex, "tab:contacts")
    for r, k in zip(rows, CASES):
        got, bad = [], []
        for body, s in re.findall(r"\(([^()]*)\)(?:\^(\\pm|[+-]))?", r[1]):
            t = [tokens.get(x) for x in body.split(",")]
            if None in t or len(t) != 3:
                bad.append(body)
                continue
            t = tuple(sorted(t, key=lambda x: xc.NAMES[k].index(x)))
            got += [(t, g) for g in {"+": (1,), "-": (-1,), "\\pm": (1, -1), "": (0,)}[s]]
        n = re.search(r"\((\d+)\)", r[0])
        rep(f"paper: list of the {len(X['triples', k])} contact triples, {k}", not bad and len(got) == len(set(got)) and set(got) == X["triples", k]
            and int(n[1]) == len(got), (bad, set(got) ^ X["triples", k]))
    rep("paper: three lists of contact triples", len(rows) == 3)
    rows = table(tex, "tab:cliques")
    order = {n: i for i, (n, _) in enumerate(names["R3"])}
    cl = sorted(X["cliques"], key=lambda x: order[x[0]])
    rep("paper: enumeration in R^3", rows[0][1:] == [names["R3"][order[x[0]]][1] for x in cl] and row(rows, "candidates") == [str(x[1]) for x in cl]
        and row(rows, "maximal cliques") == [str(x[2]) for x in cl] and row(rows, "number of lines in each") == ["16"] * 5, rows)
    mu = X["multiplicity"]
    v = [[mu[k][0][0], mu[k][1][1]] for k in CASES]
    rep("paper: multiplicities of the omitted triples", "${}$ and ${}$ for $E_7+E_7^*$, ${}$ and ${}$ for $\\R^3$, and ${}$ and ${}$ for $E_6+E_6^*$, the first for poles"
        .format(*sum(v, [])) in tex, v)
    f = F["f"]
    rep("paper: values f(n) in Step 4", f[2] == Q(621, 10) and f[3] == 87 and 106 < f[4] < 107 and 122 < f[5] < 123 and f[6] == Q(267, 2) and
        "$f(2)=62.1$, $f(3)=87$, $f(4)>106$, $f(5)>122$ and $f(6)=133.5$" in tex)
    rep("paper: ranges of rho", r"0.714\le\rho\le0.844\quad(E_7+E_7^*),\qquad 0.770\le\rho\le0.889\quad(E_6+E_6^*)" in tex)


def check_interval_text(rep, tex, readme, F):
    D, N = [F["iv"][k] for k in CASES], [F["neg"][k] for k in CASES]
    T = table(tex, "tab:results")
    M = [d["margins"] for d in D]
    ints = lambda label, v: rep(f"paper, results: {label} {v}", row(T, label) == [str(x) for x in v], row(T, label))
    ints("cells", [len(d["cells"]) for d in D])
    ints("three-variable problems", [d["three_dimensional_problems"] for d in D])
    ints("boxes", [d["total_boxes"] for d in D])
    ints("unresolved boxes", [sum(s["unresolved"] for s in d["stage3"]) for d in D])
    ints("local certificates", [13 * sum(len(s["local"]) for s in d["stage3"]) for d in D])
    ints(r"\quad of these by test (B)", [sum(x["quadratic_form_certificates"] for s in d["stage3"] for x in s["local"]) for d in D])
    r = row(T, r"finest cubes, side 2^{-\ell}")
    rep("paper, results: finest cubes", r == [rf"\ell={m['max_level']}" for m in M], r)
    for label, v, up in ((r"lower bound for the eigenvalues of all X_k(p)", [d["eigen"] for d in D], False), ("smallest pivot", [m["min_ldl_pivot"] for m in M], False),
                         (r"largest \kappa in \eqref{eq:contraction}, system \eqref{eq:linear}", [m["max_solve_contraction"] for m in M], True),
                         (r"largest \kappa in \eqref{eq:contraction}, null vectors", [m["max_null_vector_contraction"] for m in M], True),
                         (r"largest radius of the enclosure of \theta(p)", [m["max_theta_remainder"] for m in M], None),
                         ("smallest half-width of a contact box", [m["min_local_radius"] for m in M], False),
                         ("smallest boundary multiplier", [m["min_boundary_multiplier"] for m in M], False)):
        r = row(T, label) or [None] * 3
        ok = all((number(s) is not None and Q(x) <= number(s) <= Q(x) * Q(11, 10)) if up is None else rounded(s, x, up) for s, x in zip(r, v))
        rep(f"paper, results: {label}", ok and len(r) == 3, (r, v))
    r = row(T, "enclosure of w_1(p)") or ["[0,0]"] * 3
    ok = True
    for s, m in zip(r, M):
        lo, hi = (Q(x) for x in s.strip("[]").split(","))
        ok &= 0 <= Q(m["w1_range"][0]) - lo < Q(1, 10 ** 5) and 0 <= hi - Q(m["w1_range"][1]) < Q(1, 10 ** 5)
    rep("paper, results: enclosure of w_1, rounded outwards", ok, r)
    e4 = row(T, r"lower bound for the eigenvalues of all X_k(p)") or []
    rep("paper: downward-rounded eigenvalue bounds in prose match table", len(e4) == 3 and all(f"${x}$" in tex for x in e4), e4)
    md = lambda label: next((([c.strip() for c in l.strip().strip("|").split("|")][1:]) for l in readme.split("\n") if l.startswith("| " + label + " |")), None)
    r = md("lower bound for the eigenvalues of the reduced blocks")
    rep("README: eigenvalue bounds agree with the paper", r and [Q(x) for x in r] == [number(x) for x in e4], (r, e4))
    for label, v in (("cells in `p`", [str(len(d["cells"])) for d in D]), ("boxes", [group(d["total_boxes"]) for d in D]), ("unresolved boxes", ["0"] * 3),
                     ("damaged certificates rejected", [f"{n['damaged_rejected']}/{n['damaged_total']}" for n in N]),
                     ("undamaged certificates accepted", [f"{n['undamaged_accepted']}/{n['undamaged_total']}" for n in N])):
        rep(f"README: {label}", md(label) == v, md(label))
    C = table(tex, "tab:controls")
    fr = lambda a: [f"{x}/{x}" for x in a]
    for label, v in (("damage in the Taylor models in p", fr([len(n["taylor_model_controls"]) for n in N])), ("damage in the search or in its input", fr([len(n["engine_and_input_controls"]) for n in N])),
                     ("inadmissible input or options", fr([len(n["refusal_controls"]) for n in N])),
                     ("all damaged certificates rejected", [f"{n['damaged_rejected']}/{n['damaged_total']}" for n in N]), ("undamaged certificates accepted", [f"{n['undamaged_accepted']}/{n['undamaged_total']}" for n in N])):
        rep(f"paper, controls: {label}", row(C, label) == v, row(C, label))
    tot = sum(d["total_boxes"] for d in D)
    dam, und = [f"{sum(n[a] for n in N)}/{sum(n[b] for n in N)}" for a, b in (("damaged_rejected", "damaged_total"), ("undamaged_accepted", "undamaged_total"))]
    for name, t in (("paper", tex.replace("{,}", ",").replace("$", "")), ("README", readme)):
        rep(f"{name}: total {group(tot)} boxes, {dam} and {und} controls", group(tot) in t and dam in t and und in t)
        large = {int(x.replace(",", "")) for x in re.findall(r"(?<![\d.])\d{1,3}(?:,\d{3})+(?!\d)", t)}
        known = {tot, sum(d["three_dimensional_problems"] for d in D), F["total"][1]} | {d["total_boxes"] for d in D} | {l for _, l in F["parts"] + F["libs"]}
        known |= {13 * sum(len(s["local"]) for s in d["stage3"]) for d in D} | {sum(x["quadratic_form_certificates"] for s in d["stage3"] for x in s["local"]) for d in D}
        rep(f"{name}: every grouped number is a known count", large <= known, sorted(large - known))
        ratios = {x for x in re.findall(r"(?<![\d/.])\d{3}/\d{3}(?![\d/])", t)}
        ok = {dam} | {f"{len(n[c])}/{len(n[c])}" for n in N for c in ("taylor_model_controls", "engine_and_input_controls")} | {f"{n['damaged_total']}/{n['damaged_total']}" for n in N}
        rep(f"{name}: every ratio of control runs is a known count", ratios <= ok, sorted(ratios - ok))
    # bases
    P = [p for d in D for p in d["pieces"]]
    B = table(tex, "tab:basis")
    rep("paper, bases: numbers of blocks and degrees", row(B, r"blocks 0,\dots,K") == [f"K={p['blocks']}" for p in P] and row(B, "degree N") == [str(p["degree"]) for p in P])
    rep("paper, bases: numbers of parameters, equations, triples", all(row(B, a) == [str(p[b]) for p in P] for a, b in
        (("free parameters", "free_parameters"), ("forced equations", "forced_equations"), ("contact triples", "contacts"))))
    pw = [sorted({e for e in json.loads(re.search(r"e = (\[.*?\])", p["extra_functions"])[1]) if e % 2}) for p in P]
    rep("paper, bases: additional powers", row(B, r"additional powers of \abs u") == [",".join(map(str, e)) or "none" for e in pw], pw)
    i = next((i for i, r in enumerate(B) if r[0] == "sizes of the blocks"), 0)
    got = [[int(x) for x in re.findall(r"\d+", B[i][c] + "," + B[i + 1][c])] for c in range(1, 5)] if i else []
    rep("paper, bases: sizes of the blocks", got == [p["block_dimensions"] for p in P], got)
    m = re.search(r"\\label\{eq:ranks\}(.*?)\\end\{equation\}", tex, re.S)
    lines = [l for l in (m[1] if m else "").split("\n") if "\\rho" in l]
    got = [{int(a.strip("{}")): int(b) for a, b in re.findall(r"\\rho_(\d|\{\d+\})=(\d+)", l)} for l in lines]
    want = [{int(k[1:]): v for k, v in e["null_space_dimensions"].items() if v} for d in D for e in d["exact"].values()]
    rep("paper: dimensions of the spaces V_k", got == want, (got, want))
    # cells
    ends = lambda d: [Q(d["cells"][0][0])] + [Q(c[1]) for c in d["cells"]]
    m = re.search(r"the partition points are\s*\\\[(.*?)\\\]", tex, re.S)
    got = [Q(int(a.strip("{}")), int(b.strip("{}"))) if a else Q(int(c)) for a, b, c in re.findall(r"\\tfrac(\d|\{\d+\})(\d|\{\d+\})|(?<![\d{])(\d)(?=,|\s*\.)", m[1])] if m else []
    rep("paper: partition for E7", got == ends(D[0]), [str(x) for x in got])
    e = ends(D[2])
    rep("paper: partitions for R3 and E6", {b - a for a, b in zip(ends(D[1]), ends(D[1])[1:])} == {Q(1, 8)} and e == [4 + Q(i, 16) for i in range(9)] + [Q(9, 2) + Q(i, 8) for i in range(1, 13)]
        and r"The $16$ cells in $\R^3$ have length $\frac18$." in tex and r"there are $8$ cells of length $\frac1{16}$ on $[4,\frac92]$ and $12$ cells of length $\frac18$ on $[\frac92,6]$" in tex)
    rep("paper: numbers of cells and problems in the text", "$18$ cells for $E_7+E_7^*$, $16$ for $\\R^3$, and $20$ for $E_6+E_6^*$" in tex and "$468$, $416$ and $520$ problems" in tex)
    rep(f"paper: defective kernel, {F['defect']} unresolved boxes", f"${F['defect']}$ unresolved boxes" in tex)
    sch = [F["schur"][k] for k in CASES]
    rep(f"paper: blocks treated by Schur complements {sch}", row(T, r"blocks treated by \eqref{eq:schur}") == [str(x) for x in sch] and "is $%d$, $%d$ and $%d$ in the three cases" % tuple(sch) in tex)


def check_hashes(rep, tex, readme, F):
    want = {**F["statements"], **F["sources"]}
    pairs = dict(re.findall(r"\\file\{([\w./]+)\}\s*(?:&|\\\\\s*\\quad)\s*\\texttt\{([0-9a-f]{64})\}", tex))
    rep(f"paper: SHA-256 digests of {len(want)} files", pairs == want, [k for k in want if pairs.get(k) != want[k]])
    pairs = {b: a for a, b in re.findall(r"^([0-9a-f]{64})  (\S+)$", readme, re.M)}
    rep(f"README: SHA-256 digests of {len(want)} files", pairs == want, [k for k in want if pairs.get(k) != want[k]])
    for name, t in (("paper", tex), ("README", readme)):
        rep(f"{name}: no other digest", set(re.findall(r"\b[0-9a-f]{40,}\b", t)) <= set(want.values()))


def check_lean_text(rep, tex, readme, F):
    T = table(tex, "tab:inventory")
    got = [(int(r[2]), int(r[3])) for r in T if len(r) == 5 and r[2].isdigit()]
    rep("paper: Lean files and lines", got == F["parts"] + [F["total"]], (got, F["parts"], F["total"]))
    shards_col = [int(r[4]) for r in T if len(r) == 5 and r[4].isdigit()]
    M = [[c.strip().replace(",", "") for c in l.strip().strip("|").split("|")] for l in readme.split("| Part |")[-1].split("\n\n")[0].split("\n") if l.count("|") == 5]
    M = [[int(x) for x in r[1:]] for r in M if all(x.isdigit() for x in r[1:])]
    rep("README: Lean files and lines", [tuple(r[:2]) for r in M] == F["parts"] + [F["total"]], M)
    want_shards = [F["shards"][0], F["shards"][1], 0, F["shards"][2], 0, sum(F["shards"])]
    rep("paper and README: certificate shard counts match disk", shards_col == want_shards and [r[2] for r in M] == want_shards, (shards_col, want_shards))
    ax_log = ROOT / "workspace" / "axioms_and_checker.txt"
    if ax_log.exists():
        axt = read(ax_log)
        ax_lines = re.findall(r"depends on axioms: \[([^\]]+)\]", axt)
        ok_ax = len(ax_lines) >= 13 and all(set(x.strip() for x in l.split(",")) <= {"propext", "Classical.choice", "Quot.sound"} for l in ax_lines)
        ok_chk = all(f"PASS=0  {m}" in axt for m in ("PFrameEnergy.Main", "PFrameEnergy.E6Dim6P5.Main", "PFrameEnergy.Export", "PFrameR3P7.Main", "PFrameR3P7.Export"))
        rep("recorded axioms_and_checker.txt: 13 theorems standard axioms and 5 leanchecker PASS", ok_ax and ok_chk, (len(ax_lines), ok_chk))
    else:
        rep("recorded axioms_and_checker.txt exists", False, "missing")
    flat, (a, b) = tex.replace("$", "").replace("{,}", ","), F["libs"]
    s = f"{a[0]} files with {group(a[1])} lines and {b[0]} files with {group(b[1])} lines"
    rep("paper: size of the two libraries", s in re.sub(r"\s+", " ", flat), s)
    rep("README: size of the two libraries", f"{a[0]} files with {group(a[1])} lines, and `PFrameR3P7` has {b[0]} files with {group(b[1])} lines" in re.sub(r"\s+", " ", readme))
    rep("paper: numbers of certificate modules", "The certificates are divided into $%d$, $%d$ and $%d$ modules" % tuple(F["shards"]) in tex)
    ext = {"sorry", "native_decide", "decide +kernel", "#print axioms", "propext", "Classical.choice", "Quot.sound", "leanchecker", "ring", "IsLeast", "PFrameR3P7", "PFrameEnergy", "PFrameEnergy.E6Dim6P5"}
    mods, decls = set(F["mods"]), F["decls"]
    pre = ("", "PFrameEnergy.", "PFrameEnergy.E6Dim6P5.", "PFrameR3P7.")
    known = lambda n: n in ext or n in decls or any(p + n in mods for p in pre)
    names = set(re.findall(r"\\lean\{([^}]*)\}", tex.split("\\begin{document}")[-1]))
    rep(f"paper: the {len(names)} Lean names exist", len(names) > 30 and all(map(known, names)), sorted(n for n in names if not known(n)))
    main = {"PFrameEnergy.e7_p5_isLeast", "PFrameEnergy.E6Dim6P5.e6_p5_isLeast", "PFrameR3P7.r3_p7_isLeast"}
    rep("main theorems and export modules named", main | {"PFrameEnergy.Export", "PFrameR3P7.Export"} <= names and all(f"`{n}`" in readme for n in main) and main <= decls)
    ticks = [t for t in re.findall(r"`([^`\n]+)`", re.sub(r"```.*?```", "", readme, flags=re.S)) if re.fullmatch(r"PFrame[\w.]+|[a-z]\w*_\w+", t)]
    rep(f"README: the {len(set(ticks))} Lean names exist", ticks and all(known(t) or t == "w_1" for t in ticks), [t for t in ticks if not known(t)])
    targets = re.findall(r"^lake build (.*)$|^lake env leanchecker (.*)$|run `lake build ([^`]*)`", readme, re.M)
    targets = [x for g in targets for y in g for x in y.split()]
    rep("README: build targets exist", len(targets) >= 5 and set(targets) <= mods, targets)
    for name, t in (("paper", tex), ("README", readme)):
        rep(f"{name}: toolchain and axioms", "leanprover/lean4:v4.36.0" in t and all(x in t for x in ("propext", "Classical.choice", "Quot.sound")))
    ext = {"leanprover/lean4:v4.36.0", "v4.36.0", "mpmath.iv", "mpmath", "numpy", "sympy"}
    dirs = [ROOT, F["r3"], F["ivroot"], F["ivroot"] / "src"]
    files = {f for f in re.findall(r"\\file\{([^}]*)\}", tex.split("\\begin{document}")[-1])} - ext
    files |= {t for t in re.findall(r"`((?:src|paper|workspace|bb)/[\w./*]+|LICENSE|CITATION\.cff)`", readme)} | set(re.findall(r"^python (\S+)", readme, re.M))
    bad = [f for f in files if not any(list(d.glob(f)) for d in dirs)]
    rep(f"the {len(files)} files named in the texts exist", not bad, bad)
    secs, n, k = {}, 0, 0
    for m in re.finditer(r"\\(section|subsection)(\*?)\{|\\label\{(sec:\w+)\}", tex):
        if m[3]:
            secs.setdefault(m[3], f"{n}.{k}" if k else str(n))
        elif not m[2]:
            n, k = (n + 1, 0) if m[1] == "section" else (n, k + 1)
    rep("README: section number", f"Section {secs.get('sec:trust')} of the paper" in re.sub(r"\s+", " ", readme), secs.get("sec:trust"))


def check_scope(rep, tex, readme):
    """statements on scope that must be present"""
    flat = re.sub(r"\s+", " ", tex)
    need = [r"unique as a Borel probability measure on $\RP^{m-1}$, up to the action of $O(m)$", r"On the sphere $\Sph^{m-1}$ itself minimizers are never unique",
            r"The theorems concern the open intervals.", r"contains ten configurations whose optimality is conjectured but not proved there", r"The other seven rows remain open",
            r"It is stated there that the minimizing weights depend on $p$, and the energies in the table are those of the optimal weights",
            r"They do not contain uniqueness.", r"This part has not been formalized", r"There is at present no second implementation of the interval computation",
            r"which are \emph{not polynomials}", r"there is no phase transition near $p=4$"]
    rep("paper: statements on scope and limits", all(s in flat for s in need), [s for s in need if s not in flat])
    op = table(tex, "tab:open")
    want = {r"\R^3": [11], r"\R^4": [11, 24], r"\R^5": [16, 41], r"\R^6": [22], r"\R^8": [36]}
    got = {a: [int(x) for x in re.findall(r"\d+", b)] for a, b in zip(op[0][1:], op[1][1:])} if len(op) == 2 else {}
    rep("paper: the seven open rows", got == want and sum(map(len, want.values())) == 7, got)
    rep("README: the seven open rows", "`R^3` with 11 lines, `R^4` with 11 and 24, `R^5` with 16 and 41, `R^6` with 22, `R^8` with 36" in re.sub(r"\s+", " ", readme))
    bad = [s for s in flat.split(". ") if re.search(r"Table[~ ]1\b", s) and re.search(r"\b(?:wrong|error|incorrect|mistake)", s, re.I)]
    rep("paper: no claim of errors in the literature", not bad, bad)


def check_latex(rep, raw):
    tex = strip_comments(raw)
    body = re.sub(r"\\begin\{verbatim\}.*?\\end\{verbatim\}", "", tex, flags=re.S)
    depth = low = 0
    for ch in re.sub(r"\\[{}\\]", "", body):
        depth += (ch == "{") - (ch == "}")
        low = min(low, depth)
    rep("braces balanced", depth == 0 and low == 0, (depth, low))
    stack, err = [], []
    for m in re.finditer(r"\\(begin|end)\{([^}]*)\}", tex):
        if m[1] == "begin":
            stack.append(m[2])
        elif not stack or stack.pop() != m[2]:
            err.append(m[0])
            break
    rep("environments balanced", not stack and not err, (stack, err))
    clean = re.sub(r"\\\\(?:\[[^\]]*\])?", " ", re.sub(r"\\(?:lean|file|url)\{[^}]*\}", "", body))
    bad = [p[:60] for p in re.split(r"\n\s*\n", clean) if len(re.findall(r"(?<!\\)\$", p)) % 2]
    rep("dollar signs paired in every paragraph", not bad, bad[:3])
    rep("display brackets balanced", clean.count(r"\[") == clean.count(r"\]"))
    labels = re.findall(r"\\label\{([^}]*)\}", tex)
    refs = set(re.findall(r"\\(?:eq|page)?ref\{([^}]*)\}", tex))
    rep("labels unique", len(labels) == len(set(labels)), [x for x in labels if labels.count(x) > 1])
    rep(f"no undefined references ({len(refs)} used)", refs <= set(labels), sorted(refs - set(labels)))
    items = re.findall(r"\\bibitem\{([^}]*)\}", tex)
    cites = {c.strip() for g in re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]*)\}", tex) for c in g.split(",")}
    rep("bibliography has exactly the 11 entries", items == BIB, items)
    rep("every citation has an entry", cites <= set(items), sorted(cites - set(items)))
    rep("every entry is cited", set(items) <= cites, sorted(set(items) - cites))
    pk = {x.strip() for g in re.findall(r"\\usepackage(?:\[[^\]]*\])?\{([^}]*)\}", tex) for x in g.split(",")}
    rep("only allowed packages, no external files", pk <= PACKAGES and re.search(r"\\documentclass\[11pt\]\{amsart\}", tex) and
        not re.search(r"\\(?:input|include|includegraphics|bibliography|addbibresource)\b", tex), sorted(pk - PACKAGES))
    bad = []
    for spec, b in re.findall(r"\\begin\{tabular\}\{((?:[^{}]|\{(?:[^{}]|\{[^{}]*\})*\})*)\}(.*?)\\end\{tabular\}", tex, re.S):
        s = re.sub(r"@\{[^}]*\}", "", re.sub(r"p\{[^}]*\}", "p", spec))
        for line in b.split("\n"):
            if re.search(r"\\\\(\[[^\]]*\])?\s*$", line) and line.count("&") + 1 != len(s) and len(s) > 1:
                bad.append((s, line[:50]))
    rep("table rows match their column specifications", not bad, bad[:3])
    rep("title, author, address, e-mail, ORCID, date, classification", all(x in tex for x in (
        r"\title[Three two-orbit minimizers of the $p$-frame energy]{Optimal measures for the $p$-frame energy:\\ three two-orbit minimizers\\ on their full exponent intervals}",
        r"\author{Bailian He}", r"\address{Zhejiang University}", r"\email{%s}" % EMAIL, "https://orcid.org/" + ORCID, r"\date{December 2026}",
        r"\subjclass[2020]{Primary 52A40; Secondary 42A82, 52C17, 90C22, 68V20}")))


@functools.lru_cache(None)
def forbidden(t):
    return [m[0] for p in FORBIDDEN for m in re.finditer(p, t, re.I)]


def check_words(rep, name, t):
    hits = forbidden(t)
    rep(f"{name}: no forbidden words", not hits, hits)
    rep(f"{name}: no placeholders", not any(p in t for p in PLACEHOLDERS), [p for p in PLACEHOLDERS if p in t])
    rep(f"{name}: ASCII only", t.isascii(), [c for c in t if ord(c) > 127][:5])
    rep(f"{name}: only the author's e-mail address, no local path", set(re.findall(r"[\w.]+@[\w.]+\.[A-Za-z]{2,}", t)) == {EMAIL} and not re.search(r"\b[A-Z]:[\\/]", t))


def check_cff(rep, cff, license_text):
    need = ["cff-version: 1.2.0", "type: software", 'family-names: "He"', 'given-names: "Bailian"', 'affiliation: "Zhejiang University"', f'email: "{EMAIL}"',
            f'orcid: "https://orcid.org/{ORCID}"', f'repository-code: "{REPOS[0]}"', 'version: "1.0.0"', 'date-released: "2026-12-25"', "license: MIT"]
    rep("CITATION.cff: fields", all(x in cff for x in need), [x for x in need if x not in cff])
    rep("CITATION.cff: minted Zenodo DOI", 'doi: "10.5281/zenodo.25629019"' in cff)
    rep("LICENSE: MIT", license_text.startswith("MIT License") and "Copyright (c) 2026 Bailian He" in license_text)


def run(src, F, fixed):
    rep = Report()
    rep.items += fixed
    raw, readme, cff = src["tex"], src["readme"], src["cff"]
    tex = strip_comments(raw)
    for f in (lambda: check_math_text(rep, tex, readme, F), lambda: check_interval_text(rep, tex, readme, F), lambda: check_hashes(rep, tex, readme, F),
              lambda: check_lean_text(rep, tex, readme, F), lambda: check_scope(rep, tex, readme), lambda: check_latex(rep, raw), lambda: check_cff(rep, cff, F["license"])):
        try:
            f()
        except Exception as e:      # a text that cannot be parsed is a failure, not a crash
            rep("text can be parsed", False, repr(e))
    for name, t in (("paper", raw), ("README", readme), ("CITATION.cff", cff)):
        check_words(rep, name, t)
    for name, t in (("paper", raw), ("README", readme)):
        rep(f"{name}: links to the three repositories", all(r in t for r in REPOS) and set(re.findall(r"https://github\.com/[\w./-]+", t)) <= set(REPOS))
    return rep


H7 = "6be4c371c48dfb47058482c63f56a33e942df150a325472b40180df896d1eae8"
# (name, file, old text, new text)
DAMAGE = [("constant of E7", "tex", r"E_7(5)=\frac{36+16\sqrt3}{2079}", r"E_7(5)=\frac{36+16\sqrt3}{2097}"), ("constant of E6", "tex", "7661+2538", "7661+2583"),
    ("constant of R3", "tex", "162950051766899", "162950051766898"), ("weight of R3", "tex", "34887949365881205", "34887949365881206"),
    ("formula", "tex", r"\frac{1+27\cdot3^{-p}}{28}", r"\frac{1+28\cdot3^{-p}}{28}"), ("formula", "readme", "(1 + 20*2^(-p))/36", "(1 + 20*2^(-p))/35"),
    ("decimal value", "readme", "0.0424881056", "0.0424881065"), ("design weight", "tex", r"\frac8{693}", r"\frac8{639}"), ("expansion", "tex", r"\tfrac{32}{143}P_6", r"\tfrac{32}{134}P_6"),
    ("contact triple", "tex", r"(\frac12,\frac14,\frac14)^-$, $(\frac14,\frac14,\frac14)^+$, $(\frac14,x,x)^\pm$\\", r"(\frac12,\frac14,\frac14)^+$, $(\frac14,\frac14,\frac14)^+$, $(\frac14,x,x)^\pm$\\"),
    ("profile", "tex", r"$27$ at $\frac13$", r"$26$ at $\frac13$"), ("clique table", "tex", "candidates & $28$", "candidates & $27$"),
    ("cell count", "tex", "cells & $18$", "cells & $17$"), ("box count", "tex", "$5{,}682{,}510$", "$5{,}682{,}501$"), ("total of boxes", "tex", "36{,}171{,}898", "36{,}171{,}889"),
    ("total of boxes", "readme", "36,171,898", "36,171,988"), ("eigenvalue bound rounded up", "tex", r"$1.032\cdot10^{-6}$", r"$1.033\cdot10^{-6}$"),
    ("eigenvalue bound", "readme", "3.146e-06", "3.164e-06"), ("enclosure of the weight", "tex", "[0.72727,0.75901]", "[0.72728,0.75901]"),
    ("control count", "tex", "($947/947$)", "($946/947$)"), ("control count", "readme", "26/26", "25/26"), ("control table", "tex", "$38/38$", "$39/39$"),
    ("block size", "tex", "$10,9,9,8,$ &", "$10,9,8,8,$ &"), ("null space", "tex", r"\rho_{10}=4", r"\rho_{10}=5"), ("partition", "tex", r"\tfrac{95}{16}", r"\tfrac{93}{16}"),
    ("line count", "tex", "$23{,}901$", "$23{,}910$"), ("line count", "readme", "12,936", "12,963"), ("file count", "tex", "$142$ files", "$141$ files"),
    ("shard count", "tex", "& $136$", "& $135$"), ("digest", "tex", H7, H7[:-1] + "9"), ("digest", "readme", H7, H7[:-1] + "9"),
    ("digest of a source file", "tex", "97c0dec5", "97c0dec4"), ("digest assigned to the wrong file", "readme", "  pfcore.py", "  pfcert.py"),
    ("theorem name", "tex", r"\lean{PFrameR3P7.r3_p7_isLeast}", r"\lean{PFrameR3P7.r3_p7_isleast}"), ("module name", "tex", r"\lean{SlackSound}", r"\lean{SlackSounds}"),
    ("theorem name", "readme", "`PFrameEnergy.e7_p5_isLeast`", "`PFrameEnergy.e7_p5_least`"), ("file name", "tex", r"\file{src/exact_configurations.py}", r"\file{src/exact_configuration.py}"),
    ("placeholder", "tex", r"\date{December 2026}", r"\date{TBD}"), ("placeholder", "readme", "Bailian He", "[AUTHOR]"), ("placeholder", "cff", "Zhejiang University", "TODO"),
    ("forbidden word", "tex", r"\maketitle", "\\maketitle A breakthrough."), ("forbidden word", "readme", "## Results", "## Groundbreaking results"),
    ("forbidden word", "cff", '"optimal measures"', '"AI"'), ("overclaim", "tex", "We make no statement about them.", "We close Table 1."),
    ("claim of errors in the literature", "tex", "We make no statement about them.", "The weights in Table~1 are wrong."),
    ("citation", "tex", r"\cite{Park2026}", r"\cite{Park2025}"), ("uncited entry", "tex", r"Riley~\cite{Riley2026}", "Riley"), ("missing entry", "tex", r"\bibitem{CohnWoo2012}", r"\bibitem{CohnWoo2011}"),
    ("reference", "tex", r"\ref{lem:rank}", r"\ref{lem:ranks}"), ("package", "tex", r"\usepackage{booktabs}", r"\usepackage{booktabs}\usepackage{tikz}"),
    ("brace", "tex", r"\begin{abstract}", r"\begin{abstract}{"), ("environment", "tex", r"\end{lemma}", ""), ("dollar sign", "tex", "$5{,}682{,}510$", "$5{,}682{,}510"),
    ("open row", "tex", "$16$ and $41$", "$16$ and $42$"), ("scope", "tex", "They do not contain uniqueness.", ""), ("scope", "tex", "This part has not been formalized", "This part is reliable"),
    ("doi field", "cff", 'doi: "10.5281/zenodo.25629019"', 'doi: "10.5281/zenodo.25629018"'), ("ORCID", "cff", ORCID, ORCID[:-1] + "2"), ("author", "tex", r"\author{Bailian He}", r"\author{}")]


def check_log(rep, tex_path):
    log = tex_path.with_suffix(".log")
    if not log.exists() or log.stat().st_mtime < tex_path.stat().st_mtime:
        return "the log of the last compilation is missing or older than the source; it was not checked"
    t = log.read_text(encoding="utf-8", errors="replace")
    bad = re.findall(r"^(?:! .*|Overfull .*|Underfull .*|.*Warning:.*|.*undefined.*)$", t, re.M)
    rep("compilation log: no error, warning, overfull or underfull box, undefined reference", not bad, bad[:4])
    m = re.search(r"Output written on \S+ \((\d+) pages", t)
    rep("compilation log: between 22 and 30 pages", m and 22 <= int(m[1]) <= 30, m and m[1])


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    ap = argparse.ArgumentParser()
    ap.add_argument("--tex", type=pathlib.Path, default=ROOT / "paper" / "pframe_energy.tex")
    ap.add_argument("--readme", default=ROOT / "README.md")
    ap.add_argument("--cff", default=ROOT / "CITATION.cff")
    ap.add_argument("--r3", type=pathlib.Path, default=ROOT.parent / "pframe_r3_p7")
    ap.add_argument("--intervals", type=pathlib.Path, default=ROOT.parent / "pframe_intervals")
    ap.add_argument("--json")
    ap.add_argument("--no-self-test", action="store_true")
    a = ap.parse_args()
    fixed = Report()
    F = disk_facts(fixed, a.r3, a.intervals)
    F.update(r3=a.r3, ivroot=a.intervals, license=read(ROOT / "LICENSE"), conf={k: xc.Config(k) for k in CASES})
    F["schur"] = {k: schur_blocks(F["iv"][k]) for k in CASES}
    F["defect"] = defect(F["neg"]["E6"])
    src = {"tex": read(a.tex), "readme": read(a.readme), "cff": read(a.cff)}
    note = check_log(fixed, a.tex)
    rep = run(src, F, fixed.items)
    for i in rep.items:
        print(("PASS  " if i["ok"] else "FAIL  ") + i["check"] + ("" if i["ok"] else "   " + i["detail"]))
    if note:
        print("NOTE  " + note)
    controls = []
    if not a.no_self_test:
        before = {f["check"] for f in rep.failures}
        for name, which, old, new in DAMAGE:
            bad = [b["check"] for b in run({**src, which: src[which].replace(old, new, 1)}, F, fixed.items).failures if b["check"] not in before]
            controls.append({"damage": f"{name} ({which})", "applied": old in src[which], "detected": old in src[which] and bool(bad), "by": bad})
            print(("DETECTED  " if controls[-1]["detected"] else "MISSED    ") + controls[-1]["damage"] + ("" if controls[-1]["applied"] else "  (text to be damaged not found)") + "  by: " + "; ".join(bad[:3]))
    fails = len(rep.failures) + sum(not c["detected"] for c in controls)
    print(f"\n{len(rep.items)} checks, {len(rep.failures)} failures" + (f"; {len(controls)} damaged copies, {sum(c['detected'] for c in controls)} detected" if controls else ""))
    if a.json:
        pathlib.Path(a.json).write_text(json.dumps({"passed": fails == 0, "checks": rep.items, "controls": controls}, indent=1), encoding="utf-8")
    sys.exit(1 if fails else 0)


def schur_blocks(d):
    """number of blocks for which the record says that the Schur form was used"""
    n = 0
    for s in d["stage2"]:
        for v in s.values():
            if isinstance(v, list):
                n += sum(isinstance(x, str) and "schur" in x.lower() for x in v)
    return n


def defect(neg):
    """unresolved boxes for the kernel that is known to be defective"""
    for k, v in neg["engine_and_input_controls"].items():
        if "defective" in k.lower() or "original" in k.lower():
            m = re.search(r"(\d+) unresolved", v["reason"])
            if m:
                return int(m[1])


if __name__ == "__main__":
    main()
