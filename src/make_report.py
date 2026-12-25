"""Render workspace/report.md from the Step 1 JSON artifacts (no recomputation)."""
import json
W='workspace/'; p1=json.load(open(W+'phase1_baseline.json')); p2=json.load(open(W+'phase2_exactness.json')); p3=json.load(open(W+'phase3_verified.json'))
nm={'m7_p5':'R^7, p=5, E7 roots (63 lines) + E7* minimal vectors (28 lines)','m6_p5':'R^6, p=5, E6 roots (36 lines) + E6* minimal vectors (27 lines)','m3_p7':'R^3, p=7, icosahedron (6 lines) + dodecahedron (10 lines)'}
wt={'m7_p5':('7/11 + (2/33) sqrt3','4/11 - (2/33) sqrt3')}
o=[]; A=o.append
A("""# Exact 3-point certificates for three open rows of the BGMPV (2019) p-frame energy table

All numbers are copied from `phase1_baseline.json`, `phase2_exactness.json`, `phase3_verified.json` and the certificates `cert_*.json`
(script: `src/make_report.py`). "Verified" means accepted by `src/verify_exact_cert.py`, a Python/FLINT program that uses exact rational
arithmetic and Arb balls. It is computer-assisted evidence that depends on that program; the machine-checked Lean status is reported
separately in `step2_lean_report.md`.

## Claim

For a probability measure mu on S^(m-1), I_p(mu) = double integral of |<x,y>|^p. The certificates give I_p(mu) >= E* for every mu, with
equality for the listed two-orbit configuration. For unit x, y, z,

    (|<x,y>|^p + |<y,z>|^p + |<x,z>|^p)/3 = E* + K_z(x,y) + K_x(y,z) + K_y(z,x) + s(x,y,z),
    K_z(x,y) = sum_{k<=K} phi_k(|<x,z>|)^T A_k phi_k(|<y,z>|) Q_k,   A_k >= 0,   s >= 0,

where Q_k is the zonal (Gegenbauer) kernel of z-perp = R^(m-1) and phi_k,i(a) = a^(k mod 2) T_i(2a-1), i <= 8. Integrating against mu^3
gives the bound. Uniqueness of the minimizer is not claimed.

## Summary
""")
A("| case | field | E* exact | E* | K | splits | leaves (out/contact/plain/mult) | contacts | seconds | verified |"); A("|---|---|---|---|---|---|---|---|---|---|")
for c in nm:
    a,b=p3['cases'][c],p2['cases'][c]; q=a['bnb']
    A(f"| {c} | {a['field']} | {b['E_star_exact'] if c!='m3_p7' else 'coefficients below'} | {a['L_float']:.15f} | {a['K']} | {q['split']} | {q['out']}/{q['contact']}/{q['plain']}/{q['mult']} | {len(a['contacts'])} | {a['seconds']} | {a['verified']} |")
for c in nm:
    a,b=p3['cases'][c],p1[c]; ct=json.load(open(W+a['certificate'])); nul=[len(z) for z in ct['kernels']]
    A(f"\n## {c}: {nm[c]}\n"); A(f"- Field: {ct['field']}. E* coefficients in the power basis: {ct['L']}.")
    A(f"- Total orbit weights (power-basis coefficients, first orbit then second): {ct['weights'][0]} and {ct['weights'][1]}; numerically {b['orbit_weights'][0]:.12f} and {b['orbit_weights'][1]:.12f}.")
    A(f"- Two-point LP comparison: {b['two_point_LP']}.")
    A(f"- Slack polynomial: degree {a['slack_degree']} per variable, {a['slack_monomials']} monomials. Failures: {len(a['failures'])}. Certificate: {a['cert_bytes']} bytes. Maximum B&B depth: {a['bnb']['maxdepth']}.\n")
    A("| k | size | kernel dim | rank | min LDL^T pivot of the reduced block |\n|---|---|---|---|---|")
    for k,(d,n,p) in enumerate(zip(a['degrees'],nul,a['min_pivots'])): A(f"| {k} | {d+1} | {n} | {d+1-n} | {p:.3e} |")
    A("\nContacts (|inner products|, sign sector, type, certified box half-width 2^-e). A contact with a zero coordinate lies in both sectors.\n"); A("| contact | sector | type | e |\n|---|---|---|---|")
    for z in sorted(a['contacts'],key=lambda z:(z['sector'],z['contact'])): A(f"| {z['contact']} | {z['sector']:+d} | {z['type']} | {z['e']} |")
A("\n## Negative controls\n\n| control | m3_p7 | m6_p5 | m7_p5 |\n|---|---|---|---|")
T=p3['verifier_tests']; keys=[k for k in T['test_7'] if k.startswith('rejects')]; n=0
for k in keys: v=[T[f'test_{m}'][k] for m in (3,6,7)]; n+=sum(v); A(f"| {k} | "+' | '.join('rejected' if x else 'NOT REJECTED' for x in v)+" |")
A(f"\n{n} of {3*len(keys)} tampered certificates were rejected. Cross-check of the slack polynomial against raw vectors (300 random triples): maximum discrepancy "+', '.join(f"m={m}: {T[f'test_{m}']['max |polynomial - raw vector slack| on 300 random triples']:.1e}" for m in (3,6,7))+".")
A("\n## Other exponents\n\nThe following are floating-point feasibility results only, not proofs: "+', '.join(k for k,v in p2['cases'].items() if v['verdict']!='EXACT')+".")
A("\n## Discrepancy with the Step 1 brief\n\nThe floating-point starting gaps were larger than the brief stated for two cases (reproduced / claimed): "+', '.join(f"{c}: {p1[c]['gap_reproduced']:.2e} / {p1[c]['gap_claimed_in_brief']:.1e}" for c in nm)+". These gaps concern the pre-rounding kernels only; the exact certificates have zero gap.")
open(W+'report.md','w',newline='\n').write('\n'.join(o)+'\n')
