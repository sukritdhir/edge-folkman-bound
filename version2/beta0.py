#!/usr/bin/env python3
"""beta0.py -- the test with equal weights for a certificate graph (floating point; not part of any proof).
Used in Section 5 of the paper "The edge Folkman number F_e(3,3;4) is at most 271" for the graphs G272 and G271.

For the graph G of a certificate file (v/e/t lines; the numbers D and W are ignored) let M be the adjacency matrix of the
graph H_G on the edges of G (two edges adjacent if they lie in a common triangle).  With w_T = 1 for all T the smallest
possible value of sum_e d_e subject to 2 Diag(d) + 3 M >= 0 equals, by semidefinite duality,
       max { -(3/2) <M, X> : X >= 0, X_ee = 1 },
so every matrix X = V V^T with unit rows v_e gives the lower bound
       beta_0(G)  >=  - <M, V V^T> / (2 |T(G)|)
for the ratio sum d / (3 sum w) with equal weights.  If this is > 1, no certificate with equal weights exists.
The rows are improved by the mixing method (v_e <- -sum_f M_ef v_f, normalized).

Usage: python3 beta0.py FILE[.gz] [rank] [sweeps]
"""
import sys, gzip, time
import numpy as np

def main():
    name = sys.argv[1]; r = int(sys.argv[2]) if len(sys.argv) > 2 else 64; sweeps = int(sys.argv[3]) if len(sys.argv) > 3 else 600
    op = gzip.open if name.endswith(".gz") else open
    eidx = {}; nb = {}
    with op(name, "rt") as fh:
        for line in fh:
            p = line.split()
            if p and p[0] == "e":
                i, j = int(p[1]), int(p[2]); eidx[(min(i, j), max(i, j))] = len(eidx)
                nb.setdefault(i, set()).add(j); nb.setdefault(j, set()).add(i)
    m = len(eidx)
    nbr = [[] for _ in range(m)]; nt = 0
    for (i, j), e in eidx.items():
        for k in nb[i] & nb[j]:
            f = eidx[(min(i, k), max(i, k))]; g = eidx[(min(j, k), max(j, k))]
            nbr[e] += [f, g]
            if k > j: nt += 1
    print(f"{name}: {len(nb)} vertices, {m} edges, {nt} triangles", flush=True)
    idx = [np.array(a, dtype=np.int64) for a in nbr]
    rng = np.random.default_rng(1)
    V = rng.standard_normal((m, r)); V /= np.linalg.norm(V, axis=1)[:, None]
    def value():
        s = 0.0
        for e in range(m):
            if len(idx[e]): s += float(V[e] @ V[idx[e]].sum(axis=0))
        return -s / (2 * nt)          # <M, VV^T> = sum_e v_e . sum_{f ~ e} v_f
    t0 = time.time(); last = None
    for it in range(1, sweeps + 1):
        for e in range(m):
            if len(idx[e]):
                g = V[idx[e]].sum(axis=0); nrm = np.linalg.norm(g)
                if nrm > 1e-12: V[e] = -g / nrm
        if it % 25 == 0 or it == sweeps:
            V /= np.linalg.norm(V, axis=1)[:, None]
            val = value()
            print(f"sweep {it}: beta_0 >= {val:.6f}   ({time.time() - t0:.0f}s)", flush=True)
            if last is not None and abs(val - last) < 2e-7: break
            last = val
    print(f"RESULT {name}: with equal weights, sum d / (3 sum w) >= {val:.5f} (rank {r}; floating point)")

if __name__ == "__main__":
    main()
