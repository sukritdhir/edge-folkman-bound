#!/usr/bin/env python3
"""Stand-alone check of a certificate that an induced subgraph of the determinant graph over the Galois ring
GR(4,3) arrows (3,3)^e and is K4-free.

THE HOST GRAPH  (rebuilt here from its definition; only the list of vertices is read from the certificate)
  R = Z_4[x] / (x^3 + 2x^2 + x + 3), a ring with 64 elements; an element is written c0 + c1 x + c2 x^2 with
  c0, c1, c2 in {0,1,2,3}.  In R the element x has multiplicative order 7 (checked), and
  K = {x^j, -x^j : j = 0..6} is a group of 14 units (checked).
  Vertices: vectors (a, b) in R^2 with a or b a unit, two vectors being the same vertex iff they differ by a factor
  in K.  There are 4032 / 14 = 288 vertices.
  u ~ w   iff   det(u, w) = u1 w2 - u2 w1 lies in K.      (well defined and symmetric because K = -K is a group)

THE CERTIFICATE FILE  (text, optionally .gz)
  ring 4 3 1 2 1        modulus 4 and the coefficients 3,1,2,1 of the polynomial, constant term first (must be this)
  scale S               all numbers below are integers; the true values are number / S
  v n a0 a1 a2 b0 b1 b2 vertex number n is the vector (a0 + a1 x + a2 x^2, b0 + b1 x + b2 x^2)
  e i j D               edge {i,j} with D_e = D / S   (the e-lines must be exactly the adjacent pairs of listed vertices)
  t i j k w             triangle {i,j,k} with weight w_T = w / S   (any sign)

THE LEMMA  (Lemma 3 of the paper)
  Let A be the symmetric matrix indexed by the edges with A_ee = 2*D_e and A_ef = 3*w_T when e != f lie in the
  triangle T (two edges lie in at most one triangle), 0 otherwise.  If (i) A is positive definite and
  (ii) sum_e D_e <= 3 * sum_T w_T, then every red/blue coloring of the edges has a monochromatic triangle.
  Proof: a coloring x in {+1,-1}^E with no monochromatic triangle has x_a x_b + x_a x_c + x_b x_c = -1 on every
  triangle, so x^T A x = 2 sum D_e - 6 sum w_T <= 0, contradicting (i).

WHAT THIS SCRIPT CHECKS
  1. The ring data are the ones above; the listed vectors are admissible and pairwise different as vertices.  The
     graph induced on them is rebuilt from the definition with Python integers; the e-lines must be exactly its
     edges and the t-lines exactly its triangles.
  2. K4-free by brute force (no triangle has a common neighbor).
  3. (ii) in exact integer arithmetic.
  4. (i) for the integer matrix S*A, in two ways (option --pd):
     float : LAPACK Cholesky of S*A - s*I succeeds; by the backward error bound for Cholesky (Higham, Accuracy and
             Stability of Numerical Algorithms, 2nd ed., Thm 10.3:  R^T R = B + dB, |dB| <= gamma_{n+1} |R^T||R|,
             hence ||dB||_2 <= gamma_{n+1} ||R||_F^2)  lambda_min(S*A) >= s - gamma_{n+1} ||R||_F^2 > 0.
     exact : Lh = round(2^k L) for a float Cholesky factor L of S*A - s*I (nothing about L is assumed; any integer
             matrix would do).  R = 4^k (S*A - s*I) - Lh Lh^T is computed exactly; then
             4^k S*A = 4^k s I + Lh Lh^T + R >= (4^k s - ||R||_inf) I,  so S*A is positive definite if every
             absolute row sum of R is below 4^k s.   Exactness: Lh is integer and every row of Lh has sum of
             squares below 2^53 (checked in int64), so by Cauchy-Schwarz every partial sum in Lh Lh^T is an
             integer below 2^53 in absolute value and float64 arithmetic is exact in any order of summation.
             (A float64 bound on the same sums rules out int64 overflow in that check; the int64 row sums of |R|
             cannot overflow because 2 * order * max|R_ij| < 2^62.)
             2,050 entries of R are recomputed from scratch with Python integers as a control.
     exact with --extra-bits q (1 <= q <= 10): the same identity with Lh = round(2^(k+q) L), which is 2^q times
             finer.  Lh = 2^q Hi + Lo with integer matrices Hi and |Lo| <= 2^(q-1), so
             Lh Lh^T = 4^q Hi Hi^T + 2^q (Hi Lo^T + Lo Hi^T) + Lo Lo^T.  The three products are formed by BLAS and are
             exact by the same Cauchy-Schwarz argument (row sums of squares of Hi and of Lo below 2^53, and their
             product below 2^104); every integer met while they are combined is below 2^52 (asserted).
             The control with Python integers is the same.
  The shift s only has to work.  Without --shift the script takes a quarter of a float estimate of
  lambda_min(S*A); with --shift s it uses s and skips the estimate.

Usage:  python3 verify_gr.py CERTIFICATE [--pd float|exact|both|none] [--shift s] [--extra-bits q]
Needs numpy and scipy for step 4 (a few GB of memory and about a minute for --pd both).
"""
import sys, time, gzip, argparse

MOD = 4
POLY = (3, 1, 2, 1)            # x^3 + 2x^2 + x + 3, constant term first


def r_add(a, b):
    return tuple((x + y) % MOD for x, y in zip(a, b))


def r_neg(a):
    return tuple((-x) % MOD for x in a)


def r_mul(a, b):
    p = [0] * 5
    for i in range(3):
        for j in range(3):
            p[i + j] += a[i] * b[j]
    for d in (4, 3):                       # x^3 = -(2x^2 + x + 3)
        c = p[d] % MOD
        p[d] = 0
        if c:
            for j in range(3):
                p[d - 3 + j] -= c * POLY[j]
    return tuple(x % MOD for x in p[:3])


def r_det(u, w):
    return r_add(r_mul(u[0], w[1]), r_neg(r_mul(u[1], w[0])))


def read_cert(path):
    op = gzip.open if path.endswith('.gz') else open
    S = None; ring = None; V = {}; E = {}; T = {}
    with op(path, 'rt') as f:
        for line in f:
            if not line.strip() or line[0] == '#':
                continue
            x = line.split()
            if x[0] == 'scale':
                S = int(x[1])
            elif x[0] == 'ring':
                assert ring is None; ring = tuple(int(c) for c in x[1:])
            elif x[0] == 'v':
                c = [int(y) for y in x[1:8]]
                assert c[0] not in V
                V[c[0]] = (tuple(c[1:4]), tuple(c[4:7]))
            elif x[0] == 'e':
                i, j, d = map(int, x[1:4])
                key = (min(i, j), max(i, j)); assert key not in E and i != j
                E[key] = d
            elif x[0] == 't':
                i, j, k, w = map(int, x[1:5])
                key = tuple(sorted((i, j, k))); assert key not in T and len(set(key)) == 3
                T[key] = w
            else:
                raise ValueError(line)
    assert S is not None and S > 0
    return S, ring, V, E, T


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('cert')
    ap.add_argument('--pd', default='both', choices=['float', 'exact', 'both', 'none'])
    ap.add_argument('--shift', type=int, default=None)
    ap.add_argument('--extra-bits', type=int, default=0)
    args = ap.parse_args()
    t0 = time.time()
    S, ring, V, Ecert, Tcert = read_cert(args.cert)
    # the ring and the group K
    assert ring == (MOD,) + POLY, "the certificate must be for Z_4[x]/(x^3 + 2x^2 + x + 3)"
    one = (1, 0, 0); xx = (0, 1, 0)
    elements = [(a, b, c) for a in range(4) for b in range(4) for c in range(4)]
    units = set(a for a in elements if any(r_mul(a, b) == one for b in elements))
    assert len(units) == 56 and all(any(c % 2 for c in a) == (a in units) for a in elements)
    for a in elements[:16]:                                  # spot checks of the ring laws (Python integers)
        for b in elements[::5]:
            assert r_mul(a, b) == r_mul(b, a)
            for c in elements[::7]:
                assert r_mul(r_mul(a, b), c) == r_mul(a, r_mul(b, c))
                assert r_mul(a, r_add(b, c)) == r_add(r_mul(a, b), r_mul(a, c))
    pw = [one]
    for _ in range(6):
        pw.append(r_mul(pw[-1], xx))
    assert r_mul(pw[-1], xx) == one and len(set(pw)) == 7, "x must have order 7"
    K = set(pw) | set(r_neg(a) for a in pw)
    assert len(K) == 14 and all(r_mul(a, b) in K for a in K for b in K)
    # K is sum-free (this is the reason for K4-freeness; the brute-force test below does not rely on it)
    assert not any(r_add(a, b) in K for a in K for b in K)
    ids = sorted(V)
    n = len(ids)
    assert ids == list(range(n)), "vertex numbers must be 0..n-1"
    canon = {}
    for i in ids:
        a, b = V[i]
        assert a in elements and b in elements and (a in units or b in units), "vector not admissible"
        key = min((r_mul(k, a), r_mul(k, b)) for k in K)     # the vertex as a class modulo K
        assert key not in canon, "repeated vertex"
        canon[key] = i
    # the induced graph, from the definition
    adj = [0] * n
    for i in range(n):
        for j in range(i + 1, n):
            if r_det(V[i], V[j]) in K:
                adj[i] |= 1 << j; adj[j] |= 1 << i

    def bits(m):
        out = []; i = 0
        while m:
            if m & 1: out.append(i)
            m >>= 1; i += 1
        return out
    nbr = [bits(a) for a in adj]
    edges = [(i, j) for i in range(n) for j in nbr[i] if i < j]
    tris = []; k4 = 0
    for (i, j) in edges:
        common = adj[i] & adj[j]
        for k in bits(common >> (j + 1)):
            k += j + 1
            tris.append((i, j, k))
            if common & adj[k]:
                k4 += 1
    m, nt = len(edges), len(tris)
    degs = sorted(len(x) for x in nbr)
    print(f"host: determinant graph over GR(4,3) = Z_4[x]/(x^3+2x^2+x+3), K = +-<x>; certificate {args.cert}")
    print(f"vertices {n} (of 288), edges {m}, triangles {nt}, degrees {degs[0]}..{degs[-1]}")
    assert set(edges) == set(Ecert), "the e-lines are not the edges of the induced graph"
    print("the certificate lists exactly the edges of the graph induced on its vertices")
    assert set(tris) == set(Tcert), "the t-lines are not the triangles of the induced graph"
    print("the certificate lists exactly the triangles of this graph")
    print(f"triangles with a common neighbor (K4s): {k4}")
    assert k4 == 0
    print("K4-FREE: yes (brute force)")
    sumD = sum(Ecert.values()); sumW = sum(Tcert.values())
    print(f"(ii) sum D = {sumD}/{S}, 3 sum w = {3 * sumW}/{S}, ratio {sumD / (3 * sumW):.9f}: "
          f"{'OK' if sumD <= 3 * sumW else 'FAILS'}")
    assert sumD <= 3 * sumW
    assert all(d > 0 for d in Ecert.values())
    nneg = sum(1 for w in Tcert.values() if w < 0)
    print(f"weights: min {min(Tcert.values())}/{S}, max {max(Tcert.values())}/{S}, negative {nneg}; "
          f"D: min {min(Ecert.values())}/{S}, max {max(Ecert.values())}/{S}")
    if args.pd == 'none':
        return

    import numpy as np
    from scipy.linalg import lapack, blas
    import scipy.sparse as sp
    from scipy.sparse.linalg import eigsh
    eidx = {e: k for k, e in enumerate(edges)}
    ta = np.array([[eidx[(i, j)], eidx[(i, k)], eidx[(j, k)]] for (i, j, k) in tris], dtype=np.int64)
    wv = np.array([3 * Tcert[t] for t in tris], dtype=np.int64)          # S * A_ef
    dv = np.array([2 * Ecert[e] for e in edges], dtype=np.int64)          # S * A_ee
    assert int(np.abs(wv).max()) < 2 ** 40 and int(dv.max()) < 2 ** 40
    if args.shift is not None:
        s = args.shift
        print(f"shift s = {s} (given)   (largest diagonal entry {int(dv.max())})")
    else:
        # float estimate of lambda_min(S*A), only to choose the shift
        rows = np.concatenate([ta[:, 0], ta[:, 1], ta[:, 0], ta[:, 2], ta[:, 1], ta[:, 2]])
        cols = np.concatenate([ta[:, 1], ta[:, 0], ta[:, 2], ta[:, 0], ta[:, 2], ta[:, 1]])
        Asp = sp.csr_matrix((np.tile(wv.astype(float), 6), (rows, cols)), shape=(m, m)) + sp.diags(dv.astype(float))
        est = float(eigsh(Asp, k=1, which='SA', tol=1e-8, maxiter=500000)[0][0])
        print(f"float estimate: lambda_min(S*A) = {est:.3f}   (largest diagonal entry {int(dv.max())})")
        s = int(est / 4)
        del Asp
    assert s >= 1, "no room for a positive integer shift; use a larger scale"

    def build_matrix():
        B = np.zeros((m, m), dtype=np.float64)
        for a, b in ((0, 1), (0, 2), (1, 2)):
            assert not B[ta[:, a], ta[:, b]].any()          # each pair of edges lies in at most one triangle
            B[ta[:, a], ta[:, b]] = wv
            B[ta[:, b], ta[:, a]] = wv
        assert not np.diag(B).any()
        B[np.arange(m), np.arange(m)] = dv - s
        return B

    B = build_matrix()
    assert (B == B.T).all()
    L, info = lapack.dpotrf(B.T, lower=1, overwrite_a=1, clean=1)
    if info != 0:
        print(f"Cholesky FAILED (info = {info}): S*A - {s}*I is not numerically positive definite")
        sys.exit(1)
    print(f"Cholesky of S*A - {s}*I succeeded ({time.time() - t0:.0f}s)")
    del B
    if args.pd in ('float', 'both'):
        u = 2.0 ** -53
        gam = (m + 1) * u / (1 - (m + 1) * u)
        fro2 = float((L * L).sum())
        bound = gam * fro2 * 1.001
        print(f"float bound: ||R||_F^2 = {fro2:.6g}, gamma_(n+1) = {gam:.3e}, "
              f"lambda_min(S*A) >= {s} - {bound:.3e} = {s - bound:.3f}")
        print("(i) by float Cholesky + backward error bound:", "OK" if s - bound > 0 else "FAILS")
        assert s - bound > 0
    if args.pd in ('exact', 'both'):
        dmax = int(dv.max())
        SH = int((52.0 - np.log2(dmax)) // 2)
        q = args.extra_bits
        assert 0 <= q <= 10
        KK = SH + q
        Lh = np.rint(L * float(2 ** KK))
        del L
        assert np.isfinite(Lh).all() and float(np.abs(Lh).max()) < 2.0 ** 52

        def rowsq(X):
            """Largest row sum of squares of the integer-valued matrix X, exactly."""
            mx = 0; fmx = 0.0
            for i0 in range(0, m, 1024):
                blk = X[i0:i0 + 1024].astype(np.int64)
                assert (blk == X[i0:i0 + 1024]).all()
                mx = max(mx, int((blk * blk).sum(axis=1).max()))
                fmx = max(fmx, float((X[i0:i0 + 1024] ** 2).sum(axis=1).max()))
            # A float64 sum of nonnegative terms has relative error below 1e-11, so this bound shows that the true
            # sums are below 2^53; hence the int64 sums above did not overflow and mx is exact.
            assert fmx < 2.0 ** 53 * (1 - 1e-9)
            return mx

        def pair_entry(i, j):
            """entry (i, j) of S*A - s*I as a Python integer, from the certificate"""
            if i == j:
                return int(dv[i]) - s
            return pairw.get((min(i, j), max(i, j)), 0)
        pairw = {}
        for t in range(nt):
            a, b, c = (int(x) for x in ta[t]); w3 = int(wv[t])
            for x, y in ((a, b), (a, c), (b, c)):
                key = (min(x, y), max(x, y)); assert key not in pairw
                pairw[key] = w3
        rng = np.random.default_rng(1)
        sample = []
        for _ in range(2000):
            i = int(rng.integers(m)); sample.append((i, int(rng.integers(i + 1))))
        sample += [(int(i), int(i)) for i in rng.integers(m, size=50)]
        assert dmax * 4 ** SH < 2 ** 53 and int(np.abs(wv).max()) * 4 ** SH < 2 ** 53 and 1 <= s <= dmax
        scale = float(4 ** SH)

        if q == 0:
            mx = rowsq(Lh)
            print(f"exact: Lh = round(2^{SH} L); max row sum of squares = {mx} = 2^{np.log2(mx):.2f}  (must be < 2^53)")
            assert mx < 2 ** 53
            G = blas.dsyrk(1.0, Lh, lower=1)
            print(f"exact: Lh*Lh^T formed ({time.time() - t0:.0f}s)")
            expect = {}
            for (i, j) in sample:
                ri = [int(v) for v in Lh[i, :j + 1]]; rj = [int(v) for v in Lh[j, :j + 1]]
                expect[(i, j)] = 4 ** SH * pair_entry(i, j) - sum(a * b for a, b in zip(ri, rj))
            del Lh
            B = build_matrix()
            for i0 in range(0, m, 1024):
                i1 = min(m, i0 + 1024)
                # Both terms are integers below 2^53 in absolute value, so the float difference is the correctly
                # rounded exact difference; it is far below 2^53 (see max |R_ij|), hence it is the exact difference.
                G[i0:i1] = B[i0:i1] * scale - G[i0:i1]
                for r in range(i1 - i0):
                    G[i0 + r, i0 + r + 1:] = 0.0                # keep j <= i
            del B
        else:
            Hi = np.rint(Lh / float(2 ** q))
            for i0 in range(0, m, 1024):
                Lh[i0:i0 + 1024] -= Hi[i0:i0 + 1024] * float(2 ** q)   # exact: integers below 2^53
            Lo = Lh; del Lh
            assert float(np.abs(Lo).max()) <= 2 ** (q - 1)
            mxH = rowsq(Hi); mxL = rowsq(Lo)
            print(f"exact: Lh = round(2^{KK} L) = 2^{q} Hi + Lo; max row sums of squares: Hi 2^{np.log2(mxH):.2f}, "
                  f"Lo 2^{np.log2(mxL):.2f}  (each must be < 2^53, their product < 2^104)")
            assert mxH < 2 ** 53 and mxL < 2 ** 53 and mxH * mxL < 2 ** 104
            expect = {}
            for (i, j) in sample:
                ri = [int(a) * 2 ** q + int(b) for a, b in zip(Hi[i, :j + 1], Lo[i, :j + 1])]
                rj = [int(a) * 2 ** q + int(b) for a, b in zip(Hi[j, :j + 1], Lo[j, :j + 1])]
                expect[(i, j)] = 4 ** KK * pair_entry(i, j) - sum(a * b for a, b in zip(ri, rj))
            # (X.T with trans=1 gives X X^T without a Fortran-order copy of X)
            G = blas.dsyrk(1.0, Hi.T, trans=1, lower=1)         # Hi Hi^T (lower triangle), exact
            B = build_matrix()
            for i0 in range(0, m, 1024):
                i1 = min(m, i0 + 1024)
                G[i0:i1] = B[i0:i1] * scale - G[i0:i1]          # exact, as in the case q = 0
                for r in range(i1 - i0):
                    G[i0 + r, i0 + r + 1:] = 0.0
            del B
            mx1 = int(np.abs(G).max()); assert mx1 * 4 ** q < 2 ** 50
            G *= float(4 ** q)
            G2 = blas.dsyr2k(1.0, Hi.T, Lo.T, trans=1, lower=1) # Hi Lo^T + Lo Hi^T (lower triangle), exact
            del Hi
            mx2 = 0
            for i0 in range(0, m, 1024):
                i1 = min(m, i0 + 1024)
                for r in range(i1 - i0):
                    G2[i0 + r, i0 + r + 1:] = 0.0
                mx2 = max(mx2, int(np.abs(G2[i0:i1]).max()))
            assert mx2 * 2 ** q < 2 ** 50
            for i0 in range(0, m, 1024):
                G[i0:i0 + 1024] -= G2[i0:i0 + 1024] * float(2 ** q)    # integers below 2^51: exact
            del G2
            G3 = blas.dsyrk(1.0, Lo.T, trans=1, lower=1)        # Lo Lo^T (lower triangle), exact
            del Lo
            mx3 = 0
            for i0 in range(0, m, 1024):
                i1 = min(m, i0 + 1024)
                for r in range(i1 - i0):
                    G3[i0 + r, i0 + r + 1:] = 0.0
                mx3 = max(mx3, int(np.abs(G3[i0:i1]).max()))
            assert mx3 < 2 ** 50
            for i0 in range(0, m, 1024):
                G[i0:i0 + 1024] -= G3[i0:i0 + 1024]                    # integers below 2^52: exact
            del G3
            print(f"exact: the three products formed and combined ({time.time() - t0:.0f}s); "
                  f"largest integers met: 2^{np.log2(max(1, mx1 * 4 ** q)):.1f}, 2^{np.log2(max(1, mx2 * 2 ** q)):.1f}, 2^{np.log2(max(1, mx3)):.1f}")
        # G now holds the lower triangle of R = 4^KK (S*A - s*I) - Lh Lh^T
        for (i, j), v in expect.items():
            assert int(G[i, j]) == v and float(int(G[i, j])) == G[i, j]
        print("exact: 2050 entries of R agree with Python integer arithmetic")
        mxabs = 0
        for i0 in range(0, m, 1024):
            mxabs = max(mxabs, int(np.abs(G[i0:i0 + 1024]).max()))
        assert mxabs * 2 * m < 2 ** 62                           # so the int64 row sums below cannot overflow
        rowsum = np.zeros(m, dtype=np.int64)
        for i0 in range(0, m, 1024):
            i1 = min(m, i0 + 1024)
            Ri = G[i0:i1].astype(np.int64)
            assert (Ri == G[i0:i1]).all()
            Ri = np.abs(Ri)
            rowsum[i0:i1] += Ri.sum(axis=1)
            rowsum += Ri.sum(axis=0)
            rowsum[i0:i1] -= np.array([Ri[r, i0 + r] for r in range(i1 - i0)], dtype=np.int64)
        worst = int(rowsum.max()); thr = s * 4 ** KK
        print(f"exact: max |R_ij| = {mxabs}, max abs row sum of R = {worst} = 2^{np.log2(worst):.2f}, "
              f"threshold 4^{KK} * {s} = {thr}")
        print(f"exact: lambda_min(S*A) >= {s} - {worst}/4^{KK} = {s - worst / 4 ** KK:.3f}")
        print("(i) by exact integer certificate:", "OK" if worst < thr else "FAILS")
        assert worst < thr
    print(f"ALL CHECKS PASSED: K4-free on {n} vertices and arrows (3,3)^e, so Fe(3,3;4) <= {n}.  "
          f"({time.time() - t0:.0f}s)")


if __name__ == '__main__':
    main()
