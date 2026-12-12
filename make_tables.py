#!/usr/bin/env python3
"""
make_tables.py -- extracts the numbers of Table 3 of the paper "The edge Folkman number F_e(3,3;4) is at most 271"
from the logs that run_all.sh writes to the folder logs/.  Not part of any proof.

Usage:  python3 make_tables.py [LOGDIR] [--tex OUTDIR]

All lower bounds are recomputed from the integers printed in the logs and rounded DOWN:
  first program (verify_gr.py):  "exact: lambda_min(S*A) >= s - W/4^k = ..."   ->  bound = s - W/4^k
  second program (check2.py):    "(i) lambda_min(S*A) >= s - W/4^k >= ..."      ->  bound = s - W/4^k
The margin bound is bound / (largest diagonal entry), see Section 2 of the paper.
"""
import sys, re, os
from fractions import Fraction

def lines(path):
    with open(path) as fh: return fh.read().splitlines()

def floor_dec(x, digits):
    """x: Fraction >= 0; decimal string rounded down to the given number of digits after the point"""
    n = (x * 10 ** digits).__floor__()
    return f"{n // 10 ** digits}.{n % 10 ** digits:0{digits}d}"

def floor_sci(x, sig=3):
    """x: positive Fraction; (mantissa string with sig digits rounded down, exponent)"""
    e = 0
    while x >= 10: x /= 10; e += 1
    while x < 1: x *= 10; e -= 1
    return floor_dec(x, sig - 1), e

def parse_first(path):
    """a log of verify_gr.py"""
    r = {}
    for ln in lines(path):
        m = re.match(r"vertices (\d+)(?: \(of \d+\))?, edges (\d+), triangles (\d+), degrees (\d+)\.\.(\d+)", ln)
        if m: r.update(vertices=int(m[1]), edges=int(m[2]), triangles=int(m[3]), degmin=int(m[4]), degmax=int(m[5]))
        m = re.match(r"\(ii\) sum D = (\d+)/(\d+), 3 sum w = (\d+)/(\d+), ratio ([\d.]+): OK", ln)
        if m: r.update(sumD=int(m[1]), scale=int(m[2]), sumW3=int(m[3]), ratio=m[5])
        m = re.match(r"weights: min (-?\d+)/\d+, max (-?\d+)/\d+, negative (\d+); D: min (\d+)/\d+, max (\d+)/\d+", ln)
        if m: r.update(wmin=int(m[1]), wmax=int(m[2]), neg=int(m[3]), dmin=int(m[4]), dmax=int(m[5]))
        m = re.match(r"shift s = (\d+) .*\(largest diagonal entry (\d+)\)", ln)
        if m: r.update(shift=int(m[1]), maxdiag=int(m[2]))
        m = re.match(r"exact: lambda_min\(S\*A\) >= (\d+) - (\d+)/4\^(\d+) = ", ln)
        if m: r.update(bound=Fraction(int(m[1])) - Fraction(int(m[2]), 4 ** int(m[3])))
        if "ALL CHECKS PASSED" in ln: r["passed"] = True
    return r

def parse_check2(path):
    """a log of check2.py"""
    r = {}
    for ln in lines(path):
        m = re.match(r"graph: (\d+) vertices, (\d+) edges, degrees (\d+)\.\.(\d+), (\d+) triangles", ln)
        if m: r.update(vertices=int(m[1]), edges=int(m[2]), triangles=int(m[5]))
        m = re.match(r"\(ii\) sum d_e = (\d+)/(\d+), 3 sum w_T = (\d+)/(\d+): holds", ln)
        if m: r.update(sumD=int(m[1]), scale=int(m[2]), sumW3=int(m[3]))
        m = re.match(r"\(i\) lambda_min\(S\*A\) >= (\d+) - (\d+)/4\^(\d+) >= ([\d.]+) > 0\s+\(order (\d+), largest diagonal entry (\d+)\)", ln)
        if m:
            r.update(shift=int(m[1]), bound=Fraction(int(m[1])) - Fraction(int(m[2]), 4 ** int(m[3])), order=int(m[5]),
                     maxdiag=int(m[6]))
        if "CHECK2 PASSED" in ln: r["passed"] = True
    return r

def ratio9(sumD, sumW3):
    return floor_dec(Fraction(sumD, sumW3) + Fraction(5, 10 ** 10), 9)       # rounded to nine decimals

def main():
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    logdir = args[0] if args else "logs"
    texdir = sys.argv[sys.argv.index("--tex") + 1] if "--tex" in sys.argv else None
    P = lambda name: os.path.join(logdir, name + ".log")
    out3 = []

    print("Table 3 (Section 6.3)")
    for n, S in ((288, "10^2"), (272, "10^5"), (271, "10^5")):
        a = parse_first(P(f"verify_gr_{n}")); b = parse_check2(P(f"check2_{n}"))
        assert a["passed"] and b["passed"] and a["shift"] == b["shift"] and a["maxdiag"] == b["maxdiag"]
        assert (a["sumD"], a["sumW3"], a["edges"]) == (b["sumD"], b["sumW3"], b["edges"]) and a["scale"] == eval(S.replace("^", "**"))
        assert b["order"] == a["edges"] and (a["vertices"], a["triangles"]) == (b["vertices"], b["triangles"]) and a["vertices"] == n
        fa, fb = floor_dec(a["bound"], 3), floor_dec(b["bound"], 3)
        ma, mb = a["bound"] / a["maxdiag"], b["bound"] / b["maxdiag"]
        print(f"  gr{n}: scale {a['scale']}, order {a['edges']}, triangles {a['triangles']}, degrees {a['degmin']}..{a['degmax']}, "
              f"sum D {a['sumD']}, 3 sum W {a['sumW3']}, ratio {ratio9(a['sumD'], a['sumW3'])}, shift {a['shift']}, "
              f"first >= {fa}, second >= {fb}, max diag {a['maxdiag']}, margins >= {floor_sci(ma)} , {floor_sci(mb)}; "
              f"weights {a['wmin']}..{a['wmax']} ({a['neg']} negative), D {a['dmin']}..{a['dmax']}")
        out3.append(f"\\prog{{gr{n}\\_cert.txt.gz}} & ${S}$ & {a['edges']} & {ratio9(a['sumD'], a['sumW3'])} & "
                    f"{a['shift']} & {fa} & {fb}\\\\")
    if texdir:
        with open(os.path.join(texdir, "tab_results_rows.tex"), "w") as fh: fh.write("\n".join(out3) + "\n")
        print("written tab_results_rows.tex")

if __name__ == "__main__":
    main()
