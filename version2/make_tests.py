#!/usr/bin/env python3
"""
make_tests.py -- writes modified certificates and runs both verification programs on them (Section 6 of the paper,
"Further checks").  Not part of any proof: the purpose is to see that the programs do not accept wrong input.

Usage:  python3 make_tests.py gr288/gr271_cert.txt.gz OUTDIR [--run]

Seven files are written to OUTDIR:
  t1_d_times_1.001.txt     all numbers D multiplied by 1.001            -> condition (ii) fails
  t2_d_times_0.997.txt     all numbers D multiplied by 0.997            -> (ii) holds, the matrix is not positive definite
  t3_d_times_0.9999.txt    all numbers D multiplied by 0.9999           -> still a valid certificate (smaller margin)
  t4_vertex_removed.txt    the last vertex with its e- and t-lines is removed, the other numbers stay   -> (ii) fails
  t5_weight_zero.txt       the weight of the first triangle is set to 0 -> (ii) fails
  t6_edge_added.txt        an e-line is added between two common neighbors of the first edge: the graph of the file
                           then contains a K4
  t7_edge_removed.txt      the first e-line is removed (the t-lines stay): listed triples are not triangles any more
With --run the programs gr288/verify_gr.py and check2.py (expected next to this script) are started on every file,
and the verdicts are collected in OUTDIR/results.txt.  Expected: both accept t3 and reject the other six.
It also tests the positive definiteness routine of check2.py on K6 (unit weights, d = 4: positive definite) and on K5
(unit weights, d = 3: singular, must not be certified).
"""
import sys, os, gzip, subprocess, itertools

def read(name):
    op = gzip.open if name.endswith(".gz") else open
    with op(name, "rt") as fh:
        return fh.readlines()

def scaled(lines, num, den):
    out = []
    for ln in lines:
        p = ln.split()
        if p and p[0] == "e":
            out.append(f"e {p[1]} {p[2]} {int(p[3]) * num // den}\n")      # rounded down
        else:
            out.append(ln)
    return out

def main():
    src, outdir = sys.argv[1], sys.argv[2]
    run = "--run" in sys.argv
    os.makedirs(outdir, exist_ok=True)
    lines = read(src)
    vs = [int(l.split()[1]) for l in lines if l.startswith("v ")]
    es = [tuple(int(t) for t in l.split()[1:3]) for l in lines if l.startswith("e ")]
    nb = {v: set() for v in vs}
    for (i, j) in es: nb[i].add(j); nb[j].add(i)
    tests = {}
    tests["t1_d_times_1.001.txt"] = scaled(lines, 1001, 1000)
    tests["t2_d_times_0.997.txt"] = scaled(lines, 997, 1000)
    tests["t3_d_times_0.9999.txt"] = scaled(lines, 9999, 10000)
    last = max(vs)
    def has(l, v):
        p = l.split()
        if not p: return False
        if p[0] == "v": return int(p[1]) == v
        if p[0] == "e": return v in (int(p[1]), int(p[2]))
        if p[0] == "t": return v in (int(p[1]), int(p[2]), int(p[3]))
        return False
    tests["t4_vertex_removed.txt"] = [l for l in lines if not has(l, last)]
    t5 = []; done = False
    for l in lines:
        p = l.split()
        if p and p[0] == "t" and not done:
            t5.append(f"t {p[1]} {p[2]} {p[3]} 0\n"); done = True
        else: t5.append(l)
    tests["t5_weight_zero.txt"] = t5
    (a, b) = es[0]
    common = sorted(nb[a] & nb[b])
    c, d = common[0], common[1]
    assert d not in nb[c], "two common neighbors of an edge are adjacent: the graph has a K4"
    t6 = []; done = False
    for l in lines:
        if l.startswith("t ") and not done:
            t6.append(f"e {min(c, d)} {max(c, d)} 1000000\n"); done = True
        t6.append(l)
    tests["t6_edge_added.txt"] = t6
    t7 = []; done = False
    for l in lines:
        if l.startswith("e ") and not done: done = True; continue
        t7.append(l)
    tests["t7_edge_removed.txt"] = t7
    for name, content in tests.items():
        with open(os.path.join(outdir, name), "w") as fh: fh.writelines(content)
    print(f"written {len(tests)} files to {outdir}; added edge in t6: {{{c},{d}}}, common neighbors of the edge {{{a},{b}}}")
    if not run: return
    here = os.path.dirname(os.path.abspath(__file__))
    progs = [("verify_gr.py", [sys.executable, os.path.join(here, "gr288", "verify_gr.py")]),
             ("check2.py", [sys.executable, os.path.join(here, "check2.py")])]
    shift = {"t3_d_times_0.9999.txt": ["--shift", "500"]}
    res = []
    for name in sorted(tests):
        for pname, cmd in progs:
            extra = shift.get(name, ["--shift", "1361"])
            r = subprocess.run(cmd + [os.path.join(outdir, name)] + extra, capture_output=True, text=True)
            text = (r.stdout + r.stderr).strip().splitlines()
            with open(os.path.join(outdir, name.replace(".txt", f".{pname}.log")), "w") as fh: fh.write("\n".join(text) + "\n")
            ok = r.returncode == 0 and any(("ALL CHECKS PASSED" in t or "CHECK2 PASSED" in t) for t in text)
            lastline = text[-1] if text else ""
            res.append(f"{name:26s} {pname:13s} {'ACCEPTED' if ok else 'REJECTED'}   {lastline[:150]}")
            print(res[-1], flush=True)
    # the small exact tests of check2's routine
    sys.path.insert(0, here)
    import check2
    for n, d, expect in ((6, 4, True), (5, 3, False)):
        verts = list(range(n))
        edges = [(i, j, d) for i, j in itertools.combinations(verts, 2)]
        tris = [(i, j, k, 1) for i, j, k in itertools.combinations(verts, 3)]
        eidx = {(i, j): k for k, (i, j, _) in enumerate(edges)}
        alltri = set((i, j, k) for (i, j, k, _) in tris)
        cls, sgn, ncls = check2.case_classes(eidx, alltri, [], say=lambda *a: None)
        B = check2.build_matrix(eidx, edges, tris, cls, sgn, ncls)
        w = check2.exact_pd(B, ncls, 1, 26, 1, say=lambda *a: None)
        certified = (w is not None) and (w < 4 ** 26)
        res.append(f"K{n} with unit weights and d = {d}: positive definiteness {'certified' if certified else 'not certified'}"
                   f" (expected: {'certified' if expect else 'not certified'})")
        print(res[-1]); assert certified == expect
    with open(os.path.join(outdir, "results.txt"), "w") as fh: fh.write("\n".join(res) + "\n")

if __name__ == "__main__":
    main()
