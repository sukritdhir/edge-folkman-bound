#!/usr/bin/env python3
"""
spectrum_g288.py -- the minimal polynomial of the matrix M of G288 (Proposition 13 of the paper
"The edge Folkman number F_e(3,3;4) is at most 271").

G288: R = Z_4[x]/(x^3 + 2x^2 + x + 3), K = {+-x^j}; the vertices are the classes Ku of the vectors u of R^2 with
a unit entry, and Ku ~ Kw iff det(u, w) lies in K.  M is the symmetric 0/1 matrix indexed by the 9216 edges of
G288 with M[e, f] = 1 iff e != f lie in a common triangle.

The program proves, in integer arithmetic only:
  (1) p(M) = 0 for the polynomial p of degree 31 below (product of the listed factors), and
  (2) p is the minimal polynomial of M: the 17 listed factors are irreducible over the rationals, and for every
      factor f the matrix (p/f)(M) is not 0.
Every eigenvalue of M is then a root of p, and every root of p is an eigenvalue.  The smallest root of p is the smallest root of
x^3 + 18x^2 + 96x + 136, which is -6 - 4 cos(2 pi/9) = -9.06417777...  >  -28/3, and this is the eigenvalue test
lambda_min(M) > -(2/3) * 14 for G288.  (The roots are isolated below in exact rational arithmetic.)

How (1) is proved.  The entries of M^i are non-negative integers with row sums 28^i, so every entry of p(M) is at
most B = sum |c_i| 28^i in absolute value.  The program evaluates p(M) by Horner's rule modulo several primes q
below 2^31 (all intermediate numbers stay below 2^63) and finds 0 each time.  The product of the primes exceeds 2B,
hence p(M) = 0 over the integers.

Needs Python 3 with numpy and scipy (scipy only for the sparse matrix product).  About 2 GB of memory and
about 20 minutes.  Option --quick uses the action on 200 edges only (a test, not a proof).
"""
import sys, time
from fractions import Fraction
import numpy as np
import scipy.sparse as sps

# ---------------------------------------------------------------- the ring R = Z_4[x]/(x^3+2x^2+x+3)
def rmul(a, b):
    p = [0] * 5
    for i in range(3):
        for j in range(3):
            p[i + j] += a[i] * b[j]
    for d in (4, 3):                       # x^3 = 1 + 3x + 2x^2  (mod 4)
        c = p[d]; p[d] = 0
        p[d - 3] += c; p[d - 2] += 3 * c; p[d - 1] += 2 * c
    return (p[0] % 4, p[1] % 4, p[2] % 4)
def radd(a, b): return ((a[0] + b[0]) % 4, (a[1] + b[1]) % 4, (a[2] + b[2]) % 4)
def rneg(a): return ((-a[0]) % 4, (-a[1]) % 4, (-a[2]) % 4)
ELEMS = [(c0, c1, c2) for c2 in range(4) for c1 in range(4) for c0 in range(4)]
ONE, XX = (1, 0, 0), (0, 1, 0)

def build_graph():
    xp = [ONE]
    for _ in range(6): xp.append(rmul(xp[-1], XX))
    assert rmul(xp[6], XX) == ONE and len(set(xp)) == 7
    K = set(xp) | set(rneg(a) for a in xp)
    assert len(K) == 14
    assert all(rmul(a, b) in K for a in K for b in K)
    assert not any(radd(a, b) in K for a in K for b in K), "K is not sum-free"
    units = set(a for a in ELEMS if any(rmul(a, b) == ONE for b in ELEMS))
    assert len(units) == 56
    vecs = [(a, b) for a in ELEMS for b in ELEMS if a in units or b in units]
    cls = {}; reps = []
    for u in vecs:
        if u in cls: continue
        orb = set((rmul(k, u[0]), rmul(k, u[1])) for k in K)
        assert len(orb) == 14
        for v in orb: cls[v] = len(reps)
        reps.append(u)
    n = len(reps); assert n == 288
    det = lambda u, w: radd(rmul(u[0], w[1]), rneg(rmul(u[1], w[0])))
    adj = [[False] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            adj[i][j] = det(reps[i], reps[j]) in K
    assert all(adj[i][j] == adj[j][i] for i in range(n) for j in range(n)) and not any(adj[i][i] for i in range(n))
    return n, adj

def edge_matrix(n, adj):
    nb = [set(j for j in range(n) if adj[i][j]) for i in range(n)]
    edges = [(i, j) for i in range(n) for j in sorted(nb[i]) if i < j]
    eid = {e: k for k, e in enumerate(edges)}
    rows, cols = [], []
    ntri = 0
    for (i, j) in edges:
        for k in nb[i] & nb[j]:
            assert not (nb[i] & nb[j] & nb[k]), "K4 found"
            if k > j:
                ntri += 1
                a, b, c = eid[(i, j)], eid[(i, k)], eid[(j, k)]
                rows += [a, a, b, b, c, c]; cols += [b, c, a, c, a, b]
    m = len(edges)
    M = sps.csr_matrix((np.ones(len(rows), dtype=np.int64), (rows, cols)), shape=(m, m))
    assert M.max() == 1 and (M != M.T).nnz == 0 and (np.asarray(M.sum(1)).ravel() == 28).all()
    return m, ntri, M

# ---------------------------------------------------------------- the polynomial
FACTORS = [  # coefficient lists, highest degree first
    [1, -28], [1, -12], [1, -10], [1, -4], [1, -2], [1, 0], [1, 2], [1, 4], [1, 6], [1, 8],
    [1, 6, -8], [1, -6, -136], [1, -14, -56],
    [1, 18, 96, 136], [1, 12, 12, -152], [1, 12, 20, -104],
    [1, 10, -24, -312, 384, 2560, -4096],
]
def pmul(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q): r[i + j] += a * b
    return r
def product(fs):
    p = [1]
    for f in fs: p = pmul(p, f)
    return p
def peval(p, t):
    r = Fraction(0)
    for c in p: r = r * t + c
    return r
def count_sign_changes(p, lo, hi, steps):
    """number of sign changes of p on the grid lo, lo+h, ..., hi (exact rationals); also returns the first one"""
    h = Fraction(hi - lo, steps); prev = peval(p, Fraction(lo)); assert prev != 0
    changes = 0; first = None
    for s in range(1, steps + 1):
        t = Fraction(lo) + s * h; cur = peval(p, t); assert cur != 0
        if (cur > 0) != (prev > 0):
            changes += 1
            if first is None: first = (t - h, t)
        prev = cur
    return changes, first

PRIMES = [2147483647, 2147483629, 2147483587, 2147483579, 2147483563, 2147483549, 2147483543]

def no_integer_root(f):
    """f monic with integer coefficients and f(0) != 0: a rational root is an integer that divides f(0)"""
    c = abs(f[-1]); assert f[0] == 1 and c != 0
    return all(peval(f, Fraction(s * d)) != 0 for d in range(1, c + 1) if c % d == 0 for s in (1, -1))

def irreducible_mod(f, q):
    """f monic: no monic polynomial of degree 1 .. deg(f)//2 divides f modulo the prime q (trial division)"""
    import itertools
    n = len(f) - 1
    for d in range(1, n // 2 + 1):
        for tail in itertools.product(range(q), repeat=d):
            g = [1] + list(tail)
            r = [c % q for c in f]
            for i in range(n - d + 1):            # division of r by the monic polynomial g
                c = r[i]
                if c:
                    for j in range(d + 1): r[i + j] = (r[i + j] - c * g[j]) % q
            if not any(r): return False
    return True

def is_prime(q):
    if q < 2: return False
    d = 2
    while d * d <= q:
        if q % d == 0: return False
        d += 1
    return True

def main():
    quick = "--quick" in sys.argv
    t0 = time.time()
    n, adj = build_graph()
    m, ntri, M = edge_matrix(n, adj)
    print(f"G288: {n} vertices, {m} edges, {ntri} triangles, no K4; M has order {m} and row sums 28")
    assert (m, ntri) == (9216, 43008)

    p = product(FACTORS)
    assert len(p) == 32 and p[0] == 1
    B = sum(abs(c) * 28 ** i for i, c in enumerate(reversed(p)))
    print(f"p has degree {len(p) - 1};  bound for the entries of p(M): B < 2^{B.bit_length()}")

    # --- the roots of p: 10 rational roots (smallest -8) and 21 irrational ones, isolated on a rational grid
    irr = product([f for f in FACTORS if len(f) > 2])
    assert len(irr) == 22
    ch, first = count_sign_changes(irr, -10, 29, 39 * 2000)   # exact rational evaluation, grid of width 1/2000
    assert ch == 21, ch            # 21 sign changes for a polynomial of degree 21: every root is real and counted
    lo, hi = Fraction(-90642, 10000), Fraction(-90641, 10000)
    assert first[0] <= lo and hi <= first[1], first            # the smallest root lies in this grid interval ...
    cubic = [1, 18, 96, 136]
    assert peval(cubic, lo) < 0 < peval(cubic, hi)             # ... and it is the root of the cubic in (lo, hi)
    assert Fraction(-28, 3) < lo < -8
    print("p has 31 real roots: 10 rational ones (the smallest is -8) and 21 irrational ones, isolated exactly;")
    print("the smallest root of p lies in (-9.0642, -9.0641) and is a root of x^3 + 18x^2 + 96x + 136;  -28/3 = -9.3333...")

    # --- the 17 factors are irreducible over the rationals
    for f in FACTORS:
        if len(f) in (3, 4): assert no_integer_root(f), f          # degree 2 or 3: irreducible iff no rational root
        elif len(f) == 7: assert irreducible_mod(f, 3), f          # degree 6: irreducible modulo 3
        else: assert len(f) == 2
    print("the 17 factors of p are irreducible over the rationals (degrees 2, 3: no rational root; degree 6: irreducible mod 3)")

    # --- (1) p(M) = 0 modulo primes
    primes = PRIMES
    assert all(is_prime(q) for q in primes) and len(set(primes)) == len(primes)
    Q = 1
    for q in primes: Q *= q
    assert Q > 2 * B, "not enough primes"
    if quick:
        cols = list(range(0, m, m // 200))[:200]
    for q in primes:
        t1 = time.time()
        if quick:
            E = np.zeros((m, len(cols)), dtype=np.int64); E[cols, range(len(cols))] = 1
        else:
            E = np.eye(m, dtype=np.int64)
        P = (p[0] % q) * E
        for c in p[1:]:
            P = M @ P                     # entries below 28 * 2^31 < 2^36
            P %= q
            P += (c % q) * E
            P %= q
        ok = not P.any()
        print(f"p(M) = 0 modulo {q}: {ok}   ({time.time() - t1:.0f}s)")
        assert ok
        del P
    if quick:
        print("QUICK TEST ONLY (200 columns): not a proof."); return
    print(f"product of the primes > 2B, so p(M) = 0 over the integers.")

    # --- (2) minimality: (p/f)(M) e_0 != 0 modulo a prime, for every irreducible factor f
    q = primes[0]
    for idx, f in enumerate(FACTORS):
        g = product([h for k, h in enumerate(FACTORS) if k != idx])
        v0 = np.zeros(m, dtype=np.int64); v0[0] = 1
        v = (g[0] % q) * v0
        for c in g[1:]:
            v = (M @ v) % q
            v = (v + (c % q) * v0) % q
        assert v.any(), ("factor not needed", f)
    print("for every irreducible factor f of p, (p/f)(M) != 0: p is the minimal polynomial of M.")
    print(f"RESULT: every eigenvalue of M is a root of p; lambda_min(M) = -9.06417... > -28/3.  ({time.time() - t0:.0f}s)")

if __name__ == "__main__":
    main()
