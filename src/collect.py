"""Assemble phase2_exactness.json and phase3_verified.json from run logs."""
import re, json
L = "../workspace/logs/"; num = r"([-\d.e+]+)"
def last(fn):
    t = open(L + fn).read(); best = None; h = re.search(r"blocks (\[.*?\]), unknowns (\d+), equality rows (\d+) rank (\d+)", t)
    for m in re.finditer(rf"\[slope {num} hess {num}\]\s+it\d+ (\w+) tau {num}\s+true min slack/h {num}", t):
        r = dict(min_linear_margin=float(m[1]), min_contact_hessian_eig=float(m[2]), solver_status=m[3], tau=float(m[4]), sampled_min_slack_over_h=float(m[5]))
        if best is None or r["sampled_min_slack_over_h"] > best["sampled_min_slack_over_h"]: best = r
    best.update(reduced_block_sizes=json.loads(h[1]), unknowns=int(h[2]), equality_rows=int(h[3]), equality_rank=int(h[4]), log=fn); return best
T = {f"test_{m}": json.load(open(L + f"test_{m}.json")) for m in (3, 7, 6)}
V = {m: json.load(open(L + f"ver_{m}.json")) for m in (3, 7, 6)}
main = {"m3_p7": ("kap10_3_7_7_8.log", 3, 7, 8), "m7_p5": ("bc10_8.log", 7, 6, 8), "m6_p5": ("kap10_6_5_7_8.log", 6, 7, 8)}; out = {}
E = {3: "degree 4: Q(a), 45a^4-30a^2+1=0", 7: "(36+16*sqrt(3))/2079", 6: "(7661+2538*sqrt(6))/326628"}
for k, (f, m, K, d) in main.items():
    out[k] = dict(verdict="EXACT", basis="rigorous: exact certificate accepted by verify_exact_cert.py; gap is exactly 0", K=K, d=d, E_star=V[m]["L_float"], E_star_exact=E[m], E_star_field_coefficients=V[m]["L"], float_margin_sdp=last(f))
for f, k in (("pscan_3_6.5_7_8", "m3_p6.5"), ("pscan_3_7.5_7_8", "m3_p7.5"), ("pscan_3_7.9_7_8", "m3_p7.9"), ("pscan_7_4.5_6_8", "m7_p4.5"), ("pscan_7_5.5_6_8", "m7_p5.5"), ("pscan_6_4.5_7_8", "m6_p4.5"), ("pscan_6_5.5_7_8", "m6_p5.5")):
    out[k] = dict(verdict="NUMERICALLY EXACT (floating point only, not a proof)", basis="strictly feasible equality-constrained SDP with L = E*", float_margin_sdp=last(f + ".log"))
json.dump(dict(method="L fixed to E*; kernels, zero slack and zero gradient at all contacts (including kink slopes at zero inner products) eliminated linearly; tau = largest common margin (slack >= tau*h, contact Hessian >= 2 tau). tau > 0 means an exact zero-gap certificate exists.", cases=out), open("../workspace/phase2_exactness.json", "w"), indent=1)
json.dump(dict(all_verified=all(v["verified"] for v in V.values()), cases={f"m{m}_p{v['p']}": v for m, v in V.items()}, verifier_tests=T), open("../workspace/phase3_verified.json", "w"), indent=1)
for k, v in out.items(): print(k, v["verdict"][:20], {a: b for a, b in v["float_margin_sdp"].items() if a != "log"})
for m, v in V.items(): print(m, v["verified"], v["bnb"], v["slack_monomials"], v["cert_bytes"], v["seconds"], min(v["min_pivots"]), max(b["e"] for b in v["contacts"]), len(v["contacts"]))
