#!/usr/bin/env python3
"""
check2.py -- second, independent check of a certificate file (Section 6 of the paper
"The edge Folkman number F_e(3,3;4) is at most 271").

This program was written separately from the first checker (gr288/verify_gr.py) and shares no code with it.  It
knows nothing about the algebraic definition of the graphs: it reads the graph from the e-lines of the file as an
abstract graph on the numbered vertices, and it proves, for this graph G,

  (a) G contains no K4                                           (exhaustive search), and
  (b) every coloring of the edges of G with two colors contains a monochromatic triangle, by the weighted
      criterion (Lemma 3 of the paper):  let A be the symmetric matrix indexed by the edges with
      A[e,e] = 2 d_e and A[e,f] = 3 w_T if e != f are two edges of the listed triangle T, and 0 otherwise.
      If  (i) A is positive definite  and  (ii) sum_e d_e <= 3 sum_T w_T,  then G arrows (3,3).

So a run that ends with "CHECK2 PASSED" proves  F_e(3,3;4) <= number of vertices  from the file alone.

Lines of the file that are used (all other lines, such as the coordinates of the vertices, are ignored):
  scale S           the numbers D and W below are integers; d_e = D/S and w_T = W/S
  v n ...           vertex number n (only the number is used)
  e i j D           edge {i,j} with d_e = D/S
  t i j k W         triangle {i,j,k} with weight w_T = W/S (any sign)
  case i j k        (optional; the certificates of the paper have no such lines) assumption "the edge {i,j} is the
                    odd edge of the triangle {i,j,k}", see below

Positive definiteness is proved in exact integer arithmetic with the library FLINT (python-flint), whose integers
have arbitrary precision; no bound on the size of intermediate numbers is needed.  Let B = S*A, an integer matrix,
and let s >= 1 be an integer (the shift).  A Cholesky factor L of B - s*Id is computed in floating point and rounded,
Lh = round(2^k L).  Nothing is assumed about L or Lh.  The integer matrix
        R = 4^k (B - s Id) - Lh Lh^T
is computed exactly.  For a unit vector v,   4^k v^T (B - s Id) v = |Lh^T v|^2 + v^T R v >= -||R||_inf,
because R is symmetric and so its spectral norm is at most its largest absolute row sum ||R||_inf.  Hence
        lambda_min(B) >= s - ||R||_inf / 4^k        (Lemma 16 of the paper),
and the program requires the right-hand side to be positive.  The comparison is made with integers, and the bound
is printed rounded down to three decimals.

Cases (only for files with case lines; the three certificates of the paper have none).
In a coloring x in {1,-1}^E without a monochromatic triangle every triangle has exactly one odd edge, whose color
differs from that of the other two.  A line "case i j k" assumes
x_ij = -x_ik = -x_jk.  The assumed triangles of a file must be pairwise edge-disjoint.  Every coloring with these
properties is x = P y, where y has one entry for each assumed triangle and one for every other edge, and P has the
entries -1, 1, 1 on the three edges of an assumed triangle.  If P^T A P is positive definite and (ii) holds, no
coloring without a monochromatic triangle satisfies the assumptions:
        0 < y^T P^T A P y = x^T A x = 2 sum d_e - 6 sum w_T <= 0.
The program then proves this statement instead of (b).  With the option --tree and several files it checks only
that the files describe the same graph and that their case lists form a complete ternary tree, so that every
coloring without a monochromatic triangle satisfies the assumptions of one file.

Usage:   python3 check2.py FILE[.gz] [--shift s] [--bits k] [--threads n]
         python3 check2.py --tree FILE1 FILE2 ...
Needs Python 3 with numpy, scipy (LAPACK Cholesky, used only for the guess L) and python-flint.
"""
import sys, gzip, time, os
import numpy as np


def read_file(name):
    op = gzip.open if name.endswith(".gz") else open
    scale = None; verts = []; edges = []; tris = []; cases = []
    with op(name, "rt") as fh:
        for line in fh:
            p = line.split()
            if not p or p[0].startswith("#"): continue
            if p[0] == "scale": scale = int(p[1])
            elif p[0] == "v": verts.append(int(p[1]))
            elif p[0] == "e": edges.append((int(p[1]), int(p[2]), int(p[3])))
            elif p[0] == "t": tris.append((int(p[1]), int(p[2]), int(p[3]), int(p[4])))
            elif p[0] == "case": cases.append((int(p[1]), int(p[2]), int(p[3])))
    assert scale is not None and scale >= 1, "no scale line"
    return scale, verts, edges, tris, cases


def graph_checks(verts, edges, tris, say=print):
    """Checks the lists; returns (edge index, list of all triangles of the graph)."""
    vset = set(verts)
    assert len(vset) == len(verts), "a vertex number occurs twice"
    eidx = {}
    nb = {v: set() for v in verts}
    for (i, j, _) in edges:
        assert i in vset and j in vset and i != j, ("bad edge", i, j)
        key = (min(i, j), max(i, j))
        assert key not in eidx, ("edge listed twice", key)
        eidx[key] = len(eidx)
        nb[i].add(j); nb[j].add(i)
    # all triangles and all K4 of the graph, by exhaustive search
    alltri = set(); nk4 = 0
    for (i, j) in eidx:
        common = nb[i] & nb[j]
        for k in common:
            if k > j:
                alltri.add((i, j, k))
            if common & nb[k]:
                nk4 += 1
    assert nk4 == 0, "the graph contains a K4"
    listed = set()
    for (i, j, k, _) in tris:
        key = tuple(sorted((i, j, k)))
        assert len(set(key)) == 3 and key in alltri, ("listed triple is not a triangle of the graph", key)
        assert key not in listed, ("triangle listed twice", key)
        listed.add(key)
    deg = sorted(len(nb[v]) for v in verts)
    say(f"graph: {len(verts)} vertices, {len(eidx)} edges, degrees {deg[0]}..{deg[-1]}, {len(alltri)} triangles; "
        f"{len(listed)} of them listed" + (" (all)" if len(listed) == len(alltri) else " (the others have weight 0)"))
    say("no K4: every triangle was tested for a common neighbor of its three vertices")
    return eidx, alltri


def case_classes(eidx, alltri, cases, say=print):
    """Returns cls[e] = class index and sgn[e] = sign for every edge index e, and the number of classes."""
    m = len(eidx)
    cls = [-1] * m; sgn = [1] * m; ncls = 0
    used = set()
    for (i, j, k) in cases:
        assert tuple(sorted((i, j, k))) in alltri, ("case triple is not a triangle", (i, j, k))
        es = [eidx[(min(a, b), max(a, b))] for (a, b) in ((i, j), (i, k), (j, k))]
        assert not (used & set(es)), "assumed triangles are not edge-disjoint"
        used |= set(es)
        for pos, e in enumerate(es):
            cls[e] = ncls; sgn[e] = -1 if pos == 0 else 1       # the odd edge {i,j} gets the sign -1
        ncls += 1
    for e in range(m):
        if cls[e] < 0:
            cls[e] = ncls; ncls += 1
    if cases:
        say(f"{len(cases)} case assumptions on edge-disjoint triangles: {m} edges in {ncls} classes")
    return cls, sgn, ncls


def build_matrix(eidx, edges, tris, cls, sgn, ncls):
    """The integer matrix S * P^T A P as a dictionary {(a,b): value}, a <= b, and its diagonal."""
    B = {}
    def add(a, b, val):
        if a > b: a, b = b, a
        B[(a, b)] = B.get((a, b), 0) + val
    for (i, j, D) in edges:
        e = eidx[(min(i, j), max(i, j))]
        add(cls[e], cls[e], 2 * D)                                 # sign^2 = 1
    for (i, j, k, W) in tris:
        a, b, c = sorted((i, j, k))
        e1, e2, e3 = eidx[(a, b)], eidx[(a, c)], eidx[(b, c)]
        for (e, f) in ((e1, e2), (e1, e3), (e2, e3)):
            val = 3 * W * sgn[e] * sgn[f]
            if cls[e] == cls[f]:
                add(cls[e], cls[e], 2 * val)                       # A[e,f] and A[f,e] both land on the diagonal
            else:
                add(cls[e], cls[f], val)
    return B


def exact_pd(B, n, shift, bits, threads, say=print):
    """Returns ||R||_inf for R = 4^bits (B - shift*Id) - Lh Lh^T, computed exactly (B: dict of the upper part)."""
    import scipy.linalg
    import flint
    try:
        flint.ctx.threads = threads
    except Exception:
        pass
    t0 = time.time()
    F = np.zeros((n, n), dtype=np.float64)
    for (a, b), val in B.items():
        F[a, b] = F[b, a] = float(val)
    F[np.diag_indices(n)] -= float(shift)
    try:
        L = scipy.linalg.cholesky(F, lower=True, overwrite_a=True, check_finite=False)
    except np.linalg.LinAlgError:
        say(f"the floating-point Cholesky factorization of S*A - {shift}*Id failed: no proof with this shift")
        return None
    say(f"guess: floating-point Cholesky factor of S*A - {shift}*Id   ({time.time() - t0:.0f}s)")
    L *= float(2 ** bits)
    np.rint(L, out=L)
    assert np.abs(L).max() < 2.0 ** 62
    Lh = np.tril(L).astype(np.int64)          # an integer lower triangular matrix; nothing else is assumed about it
    del L, F
    t0 = time.time()
    rows_of = [[] for _ in range(n)]          # the nonzero entries of B, row by row
    for (a, b), val in B.items():
        rows_of[a].append((b, val))
        if a != b: rows_of[b].append((a, val))
    four_k = 4 ** bits
    rowsum = [0] * n                          # absolute row sums of R, as Python integers
    blk = 1024
    starts = list(range(0, n, blk))
    for bi, b0 in enumerate(starts):
        b1 = min(n, b0 + blk)
        # rows b0..b1-1 of Lh vanish in the columns >= b1, so only the columns < b1 are needed
        LbT = flint.fmpz_mat(b1, b1 - b0, Lh[b0:b1, :b1].T.ravel().tolist())
        for a0 in starts[bi:]:
            a1 = min(n, a0 + blk)
            La = flint.fmpz_mat(a1 - a0, b1, Lh[a0:a1, :b1].ravel().tolist())
            P = (La * LbT).tolist()           # exact: the entries (r, c) of Lh Lh^T, a0 <= r < a1, b0 <= c < b1
            Rm = []
            for r in range(a0, a1):
                row = [-int(x) for x in P[r - a0]]
                for (c, val) in rows_of[r]:
                    if b0 <= c < b1:
                        row[c - b0] += four_k * val
                if b0 <= r < b1:
                    row[r - b0] -= four_k * shift
                Rm.append(row)                # row = the entries R[r, b0..b1-1]
                rowsum[r] += sum(map(abs, row))
            if a0 != b0:                      # by symmetry the same entries are R[c, r]: add them to the rows c
                for c, col in zip(range(b0, b1), zip(*Rm)):
                    rowsum[c] += sum(map(abs, col))
    worst = max(rowsum)
    say(f"exact: R = 4^{bits} (S*A - {shift} Id) - Lh Lh^T computed with FLINT integers; "
        f"largest absolute row sum = {worst} = 2^{np.log2(float(worst)) if worst else 0:.2f}   ({time.time() - t0:.0f}s)")
    return worst


def check_file(name, shift=None, bits=26, threads=None, say=print):
    t0 = time.time()
    scale, verts, edges, tris, cases = read_file(name)
    say(f"file {os.path.basename(name)}: scale {scale}, {len(verts)} v-lines, {len(edges)} e-lines, "
        f"{len(tris)} t-lines, {len(cases)} case lines")
    eidx, alltri = graph_checks(verts, edges, tris, say)
    # (ii)
    sumD = sum(D for (_, _, D) in edges); sumW = sum(W for (_, _, _, W) in tris)
    assert all(D > 0 for (_, _, D) in edges), "a number d_e is not positive"
    ok2 = sumD <= 3 * sumW
    say(f"(ii) sum d_e = {sumD}/{scale}, 3 sum w_T = {3 * sumW}/{scale}: " + ("holds" if ok2 else "FAILS"))
    assert ok2
    neg = sum(1 for t in tris if t[3] < 0)
    say(f"weights: min {min(t[3] for t in tris)}/{scale}, max {max(t[3] for t in tris)}/{scale}, {neg} negative; "
        f"d: min {min(e[2] for e in edges)}/{scale}, max {max(e[2] for e in edges)}/{scale}")
    cls, sgn, ncls = case_classes(eidx, alltri, cases, say)
    B = build_matrix(eidx, edges, tris, cls, sgn, ncls)
    n = ncls
    diag = [B.get((a, a), 0) for a in range(n)]
    assert min(diag) > 0
    if shift is None:
        # a guess from the smallest eigenvalue of the floating-point matrix (plays no role in the proof)
        import scipy.linalg
        F = np.zeros((n, n), dtype=np.float64)
        for (a, b), val in B.items(): F[a, b] = F[b, a] = float(val)
        lam = scipy.linalg.eigh(F, eigvals_only=True, subset_by_index=[0, 0], check_finite=False)[0]
        del F
        say(f"floating-point estimate of lambda_min(S*A): {lam:.3f}")
        assert lam > 0, "the matrix does not seem to be positive definite"
        shift = max(1, int(lam * 0.9))
    threads = threads or os.cpu_count() or 1
    worst = exact_pd(B, n, shift, bits, threads, say)
    assert worst is not None, "no proof (try a smaller --shift)"
    four_k = 4 ** bits
    assert worst < four_k * shift, "the residual is too large (try more --bits or a smaller --shift)"
    milli = (1000 * (four_k * shift - worst)) // four_k          # the bound in thousandths, rounded down
    what = "S*P^T A P" if cases else "S*A"
    say(f"(i) lambda_min({what}) >= {shift} - {worst}/4^{bits} >= {milli // 1000}.{milli % 1000:03d} > 0   "
        f"(order {n}, largest diagonal entry {max(diag)})")
    nv = len(verts)
    if cases:
        say(f"CHECK2 PASSED for this case: no K4, and no coloring without a monochromatic triangle satisfies the "
            f"{len(cases)} assumptions.  ({time.time() - t0:.0f}s)")
    else:
        say(f"CHECK2 PASSED: the graph has {nv} vertices, contains no K4 and arrows (3,3); "
            f"hence F_e(3,3;4) <= {nv}.  ({time.time() - t0:.0f}s)")
    return True


def check_tree(names, say=print):
    """The files have the same graph, and their case lists form a complete ternary tree."""
    data = []
    for nm in names:
        scale, verts, edges, tris, cases = read_file(nm)
        g = (frozenset(verts), frozenset((min(i, j), max(i, j)) for (i, j, _) in edges))
        leaf = tuple((frozenset((i, j, k)), frozenset((i, j))) for (i, j, k) in cases)
        data.append((g, leaf))
    assert all(d[0] == data[0][0] for d in data), "the files do not describe the same graph"
    def complete(leaves):
        if len(leaves) == 1 and leaves[0] == ():
            return True
        if any(l == () for l in leaves): return False
        T = leaves[0][0][0]
        if any(l[0][0] != T for l in leaves): return False
        a, b, c = sorted(T)
        for odd in (frozenset((a, b)), frozenset((a, c)), frozenset((b, c))):
            sub = [l[1:] for l in leaves if l[0][1] == odd]
            if not sub or not complete(sub): return False
        return True
    ok = complete([d[1] for d in data])
    say(f"{len(names)} files, the same graph in all of them; complete ternary tree of cases: {ok}")
    assert ok
    say("CHECK2 TREE PASSED: every coloring without a monochromatic triangle satisfies the assumptions of one file.")
    return True


def main(argv):
    if "--tree" in argv:
        return check_tree([a for a in argv[1:] if a != "--tree"])
    args = argv[1:]; shift = None; bits = 26; threads = None; files = []
    i = 0
    while i < len(args):
        if args[i] == "--shift": shift = int(args[i + 1]); i += 2
        elif args[i] == "--bits": bits = int(args[i + 1]); i += 2
        elif args[i] == "--threads": threads = int(args[i + 1]); i += 2
        else: files.append(args[i]); i += 1
    assert len(files) == 1, __doc__
    return check_file(files[0], shift, bits, threads)


if __name__ == "__main__":
    main(sys.argv)
