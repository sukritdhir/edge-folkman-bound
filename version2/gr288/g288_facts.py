#!/usr/bin/env python3
"""
g288_facts.py -- the facts about the graph G288 that the paper "The edge Folkman number F_e(3,3;4) is at most 271"
states in Sections 3.2 and 3.3 (Lemmas 9 and 10, Proposition 12) and in Proposition 14, checked by exhaustive
computation, and the comparison of the three certificate files with the graphs of Theorem 2.

It is independent of verify_gr.py and of check2.py (no shared code).  Python 3 only, no packages.  Less than a minute.

Usage:  python3 g288_facts.py [gr288_cert.txt.gz gr272_cert.txt.gz gr271_cert.txt.gz]

Definitions.  R = Z_4[x]/(x^3 + 2x^2 + x + 3); an element c0 + c1 x + c2 x^2 is the triple (c0, c1, c2).
K = {+-x^j : 0 <= j < 7}.  A vector (a, b) of R^2 is unimodular if a or b is a unit.  The vertices of G288 are the
classes [u] = Ku of the unimodular vectors, and [u] ~ [w] iff det(u, w) = u1 w2 - u2 w1 lies in K.
"""
import sys, gzip, itertools
from collections import Counter

# ------------------------------------------------------------------ the ring
def rmul(a, b):
    p = [0] * 5
    for i in range(3):
        for j in range(3):
            p[i + j] += a[i] * b[j]
    for d in (4, 3):                      # x^3 = 1 + 3x + 2x^2 (mod 4), because x^3 + 2x^2 + x + 3 = 0
        c = p[d]; p[d] = 0
        p[d - 3] += c; p[d - 2] += 3 * c; p[d - 1] += 2 * c
    return (p[0] % 4, p[1] % 4, p[2] % 4)
def radd(a, b): return ((a[0] + b[0]) % 4, (a[1] + b[1]) % 4, (a[2] + b[2]) % 4)
def rneg(a): return ((-a[0]) % 4, (-a[1]) % 4, (-a[2]) % 4)
def rsub(a, b): return radd(a, rneg(b))
R = [(c0, c1, c2) for c0 in range(4) for c1 in range(4) for c2 in range(4)]
ZERO, ONE, TWO, X = (0, 0, 0), (1, 0, 0), (2, 0, 0), (0, 1, 0)
def det(u, w): return rsub(rmul(u[0], w[1]), rmul(u[1], w[0]))
def smul(r, u): return (rmul(r, u[0]), rmul(r, u[1]))
def vadd(u, w): return (radd(u[0], w[0]), radd(u[1], w[1]))

def main(files):
    # ---------------- 1. the ring and the group K
    for a in R:
        for b in R:
            assert rmul(a, b) == rmul(b, a)
            for c in R:
                assert rmul(rmul(a, b), c) == rmul(a, rmul(b, c))
                assert rmul(a, radd(b, c)) == radd(rmul(a, b), rmul(a, c))
    x2 = rmul(X, X); x3 = rmul(x2, X)
    assert radd(radd(radd(x3, rmul(TWO, x2)), X), (3, 0, 0)) == ZERO          # x^3 + 2x^2 + x + 3 = 0
    # (x - 1)(x^3 + 2x^2 + x + 3)(x^3 + 3x^2 + 2x + 3) = x^7 - 1 in Z_4[x]   (coefficient lists, constant term first)
    def pmul4(p, q):
        r = [0] * (len(p) + len(q) - 1)
        for i, a in enumerate(p):
            for j, b in enumerate(q): r[i + j] = (r[i + j] + a * b) % 4
        return r
    assert pmul4(pmul4([3, 1], [3, 1, 2, 1]), [3, 2, 3, 1]) == [3, 0, 0, 0, 0, 0, 0, 1]
    xp = [ONE]
    for _ in range(7): xp.append(rmul(xp[-1], X))
    assert xp[7] == ONE and len(set(xp[:7])) == 7                              # x has order 7
    red = set(tuple(c % 2 for c in a) for a in xp[:7])
    assert len(red) == 7 and (0, 0, 0) not in red                              # <x> maps bijectively onto F_8^*
    K = set(xp[:7]) | set(rneg(a) for a in xp[:7])
    assert len(K) == 14 and rneg(ONE) in K and all(rmul(a, b) in K for a in K for b in K)
    assert not any(radd(a, b) in K for a in K for b in K)                      # K is sum-free
    units = set(a for a in R if any(rmul(a, b) == ONE for b in R))
    twoR = set(rmul(TWO, a) for a in R)
    assert len(units) == 56 and len(twoR) == 8 and units | twoR == set(R) and not (units & twoR)
    assert set(a for a in R if rmul(TWO, a) == ZERO) == twoR                   # 2r = 0 iff r in 2R
    assert all(rmul(a, a) == rmul(radd(a, t), radd(a, t)) for a in R for t in twoR)   # squares depend on a mod 2R
    print("ring: x has order 7; K = {+-x^j} is a group of 14 units with -1 in K and without solutions of a + b = c;")
    print("      56 units, the non-units are the 8 elements of 2R")

    # ---------------- 2. the graph
    vecs = [(a, b) for a in R for b in R if a in units or b in units]
    assert len(vecs) == 4032
    cls = {}; reps = []
    for u in vecs:
        if u in cls: continue
        orb = set(smul(k, u) for k in K); assert len(orb) == 14
        for v in orb: cls[v] = len(reps)
        reps.append(u)
    n = len(reps); assert n == 288
    nb = [set() for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if det(reps[i], reps[j]) in K: nb[i].add(j)
    assert all((i in nb[j]) == (j in nb[i]) for i in range(n) for j in range(n)) and all(i not in nb[i] for i in range(n))
    assert all(len(s) == 64 for s in nb)
    edges = [(i, j) for i in range(n) for j in nb[i] if i < j]
    assert len(edges) == 9216
    assert all(len(nb[i] & nb[j]) == 14 for (i, j) in edges)                   # 14 triangles on every edge
    ntri = sum(len(nb[i] & nb[j]) for (i, j) in edges) // 3
    assert ntri == 43008
    assert not any(nb[i] & nb[j] & nb[k] for (i, j) in edges for k in nb[i] & nb[j])   # no K4
    print("G288: 288 vertices, regular of degree 64, 9216 edges, 43008 triangles, 14 on every edge, no K4")

    # ---------------- 3. fibers and parts
    def fiber_key(u):       # the point of the projective line over R: the set of all unit multiples
        return min(smul(r, u) for r in units)
    def part_key(u):        # the point of the projective line over R/2R = F_8
        return min(tuple(tuple(c % 2 for c in e) for e in smul(r, u)) for r in units)
    fib = [fiber_key(u) for u in reps]; part = [part_key(u) for u in reps]
    fibers = {}; parts = {}
    for i in range(n):
        fibers.setdefault(fib[i], []).append(i); parts.setdefault(part[i], []).append(i)
    assert len(fibers) == 72 and all(len(f) == 4 for f in fibers.values())
    assert len(parts) == 9 and all(len(p) == 32 for p in parts.values())
    assert all(len(set(fib[i] for i in p)) == 8 for p in parts.values())       # a part consists of 8 fibers
    for i in range(n):
        assert not any(part[j] == part[i] for j in nb[i])                      # no edges inside a part
        cnt = {}
        for j in nb[i]: cnt[fib[j]] = cnt.get(fib[j], 0) + 1
        assert len(cnt) == 64 and set(cnt.values()) == {1}                     # one neighbor in every fiber outside
    # common neighbors of non-adjacent vertices
    for i in range(n):
        for j in range(i + 1, n):
            if j in nb[i]: continue
            c = len(nb[i] & nb[j])
            assert c == (0 if fib[i] == fib[j] else 16 if part[i] == part[j] else 14)
    # between two parts: four disjoint complete bipartite graphs K_{8,8}
    pk = sorted(parts)
    for a, b in itertools.combinations(pk, 2):
        comps = set()
        for i in parts[a]:
            side_b = frozenset(j for j in nb[i] if part[j] == b); assert len(side_b) == 8
            side_a = frozenset(k for k in parts[a] if nb[k] >= side_b)
            assert len(side_a) == 8 and all(frozenset(j for j in nb[k] if part[j] == b) == side_b for k in side_a)
            comps.add((side_a, side_b))
        assert len(comps) == 4
    print("fibers and parts: 72 fibers of 4 vertices, 9 parts of 8 fibers; no edge inside a part; every vertex has")
    print("      exactly one neighbor in each fiber of the other parts; two parts span four disjoint K_{8,8};")
    print("      non-adjacent vertices have 0 (same fiber), 16 (same part) or 14 (different parts) common neighbors")

    # ---------------- 4. the adjacency matrix: (A - 64)(A - 8) A (A + 8) = 0 and the multiplicities from traces
    A = [[1 if j in nb[i] else 0 for j in range(n)] for i in range(n)]
    def matmul(P, Q):
        Qt = list(zip(*Q))
        return [[sum(p * q for p, q in zip(row, col) if p) for col in Qt] for row in P]
    def shift(P, c): return [[P[i][j] + (c if i == j else 0) for j in range(n)] for i in range(n)]
    A2 = matmul(A, A)
    prod = matmul(matmul(shift(A, -64), shift(A, -8)), matmul(A, shift(A, 8)))
    assert all(v == 0 for row in prod for v in row)
    tr2 = sum(A2[i][i] for i in range(n)); tr3 = sum(A2[i][j] * A[j][i] for i in range(n) for j in range(n))
    assert tr2 == 288 * 64 and tr3 == 6 * 43008
    # multiplicities m8, m0, m_8 of 8, 0, -8 (64 is simple: the graph is connected, see below)
    # 1 + m8 + m0 + m_8 = 288,  64 + 8 m8 - 8 m_8 = 0,  64^2 + 64 m8 + 64 m_8 = tr2
    m8, m0, m_8 = 108, 63, 116
    assert 1 + m8 + m0 + m_8 == 288 and 64 + 8 * m8 - 8 * m_8 == 0 and 64 ** 2 + 64 * (m8 + m_8) == tr2
    seen = {0}; stack = [0]
    while stack:
        i = stack.pop()
        for j in nb[i]:
            if j not in seen: seen.add(j); stack.append(j)
    assert len(seen) == n
    print("adjacency matrix: (A - 64)(A - 8)A(A + 8) = 0; eigenvalues 64, 8, 0, -8 with multiplicities 1, 108, 63, 116")

    # ---------------- 5. the vertex sets U, W and the vertex z of Theorem 2(c); Proposition 14
    u = (x2, x2); w = (x2, radd(X, x2))                       # u = (x^2, x^2), w = (x^2, x + x^2)
    assert det(u, w) == x3 and x3 in K
    lam = [ZERO, ONE, X, x2, radd(ONE, X), radd(ONE, x2), radd(X, x2), radd(radd(ONE, X), x2)]   # R modulo 2R
    U = set(cls[vadd(u, smul(rmul(TWO, l), w))] for l in lam)
    W = set(cls[vadd(w, smul(rmul(TWO, m), u))] for m in lam)
    assert len(U) == 8 and len(W) == 8 and not (U & W)
    assert len(set(fib[i] for i in U)) == 8 and len(set(fib[i] for i in W)) == 8   # one vertex in each fiber of a part
    assert len(set(part[i] for i in U)) == 1 and len(set(part[i] for i in W)) == 1
    assert all(j in nb[i] for i in U for j in W)                                 # complete bipartite
    assert not any(j in nb[i] for i in U for j in U) and not any(j in nb[i] for i in W for j in W)
    iu, iw = cls[u], cls[w]
    assert U == set(j for j in nb[iw] if part[j] == part[iu]) and W == set(j for j in nb[iu] if part[j] == part[iw])
    z = cls[((1, 0, 3), ZERO)]                                                   # z = (1 + 3x^2, 0)
    assert part[z] not in (part[iu], part[iw]) and len(nb[z] & U) == 2 and len(nb[z] & W) == 2
    assert z not in U | W and part[iu] != part[iw]
    outside = [i for i in range(n) if part[i] not in (part[iu], part[iw])]
    assert all(len(nb[i] & U) == 2 and len(nb[i] & W) == 2 for i in outside)
    print("U = {[u + 2 lambda w]} and W = {[w + 2 mu u]} for u = (x^2, x^2), w = (x^2, x + x^2): 8 + 8 vertices that")
    print("      span a complete bipartite graph K_{8,8}; U = N(w) in the part of u, W = N(u) in the part of w;")
    print("      z = [(1 + 3x^2, 0)] lies in a third part and has two neighbors in U and two in W")
    print("      every vertex outside the parts of u and w has exactly two neighbors in U and two in W")
    deleted = {288: set(), 272: U | W, 271: U | W | {z}}
    expected = {288: (9216, 43008, {64: 288}), 272: (8256, 36736, {60: 224, 64: 48}),
                271: (8196, 36340, {59: 48, 60: 175, 63: 12, 64: 36})}
    for size, D in deleted.items():
        keep = [i for i in range(n) if i not in D]
        e = sum(1 for (i, j) in edges if i not in D and j not in D)
        t = sum(len([k for k in nb[i] & nb[j] if k not in D]) for (i, j) in edges if i not in D and j not in D) // 3
        degs = dict(sorted(Counter(len(nb[i] - D) for i in keep).items()))
        assert (len(keep), (e, t, degs)) == (size, expected[size])
        print(f"      G288 minus {len(D)} vertices: {len(keep)} vertices, {e} edges, {t} triangles; "
              f"degrees (degree: number of vertices) {degs}")

    # ---------------- 6. the certificate files
    for name in files:
        op = gzip.open if name.endswith(".gz") else open
        vid = {}; elist = set(); tlist = set(); ring = None
        with op(name, "rt") as fh:
            for line in fh:
                p = line.split()
                if not p or p[0].startswith("#"): continue
                if p[0] == "ring": ring = [int(t) for t in p[1:]]
                elif p[0] == "v":
                    c = [int(t) for t in p[2:8]]
                    vec = ((c[0], c[1], c[2]), (c[3], c[4], c[5]))
                    assert vec in cls, ("not a unimodular vector", vec)
                    vid[int(p[1])] = cls[vec]
                elif p[0] == "e": elist.add(frozenset((int(p[1]), int(p[2]))))
                elif p[0] == "t": tlist.add(frozenset((int(p[1]), int(p[2]), int(p[3]))))
        assert ring == [4, 3, 1, 2, 1], ring                   # modulus 4, polynomial 3 + x + 2x^2 + x^3
        assert len(set(vid.values())) == len(vid)              # different lines are different vertices
        back = {g: f for f, g in vid.items()}
        present = set(vid.values())
        induced = set(frozenset((back[i], back[j])) for (i, j) in edges if i in present and j in present)
        assert induced == elist, "the e-lines are not the edges of the induced subgraph"
        tri = set()
        for (i, j) in edges:
            if i in present and j in present:
                for k in nb[i] & nb[j]:
                    if k in present: tri.add(frozenset((back[i], back[j], back[k])))
        assert tri == tlist, "the t-lines are not the triangles of the induced subgraph"
        missing = set(range(n)) - present
        assert len(present) in deleted and missing == deleted[len(present)], "the vertex set is not the one of the paper"
        print(f"{name}: the graph of the file is G288 minus the {len(missing)} vertices named in the paper "
              f"({len(present)} vertices, {len(elist)} edges, {len(tlist)} triangles)")
    print("ALL FACTS CHECKED")

if __name__ == "__main__":
    main(sys.argv[1:])
