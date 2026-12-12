"""Generate the data files of the Lean proof Fe(3,3;4) <= 271.

Input: the certificate gr271_cert.txt.gz of the supplement of the paper (Zenodo, version 2): the graph
G271 = G288 minus 17 vertices, a number d_e for every edge and a weight w_T for every triangle (Lemma 3).

An automorphism g of G288 of order 12 that maps G271 to itself, and whose nontrivial powers fix no edge
of G271, is used to average the certificate and to split the matrix of Lemma 3 into 12 Hermitian blocks
of size 683 (one block for each character of the cyclic group <g>).  The blocks for characters of the
same order d share one certificate, written in the coordinates of Z[xi] (xi a primitive d-th root of
unity): six certificates, for d = 1, 2, 3, 4, 6, 12.  Nothing in the Lean proof depends on how the data
were found: the kernel checks every property that is used.

The permutation g (below, in the numbering of G288 of g288.py) is a semilinear map of the Galois ring
that maps the 17 deleted vertices to themselves (it lies in their stabilizer, a group of order 24).

Usage (from the root of the Lean project):  python3 gen/gen271.py PATH/gr271_cert.txt.gz [OUTDIR]
Writes Tables.lean, Cells.lean, Cert1.lean ... Cert12.lean and Bounds1.lean ... Bounds12.lean to OUTDIR
(default Folkman271/Data).
"""
import gzip, os, sys
import numpy as np
sys.set_int_max_str_digits(0)
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import g288 as G

ROOT = os.path.dirname(HERE)
CERT = sys.argv[1]
OUT = sys.argv[2] if len(sys.argv) > 2 else os.path.join(ROOT, 'Folkman271', 'Data')
n0 = G.n
G288PERM = [24, 275, 97, 181, 96, 165, 46, 119, 132, 216, 185, 8, 170, 28, 266, 252, 27, 269, 227, 124, 13, 182, 206, 287, 152, 95, 122, 82, 172, 180, 39, 279, 163, 80, 203, 91, 232, 20, 192, 246, 177, 210, 142, 40, 6, 197, 98, 159, 259, 229, 25, 150, 101, 145, 274, 49, 63, 70, 53, 0, 272, 113, 109, 19, 238, 87, 260, 77, 221, 183, 215, 283, 66, 131, 251, 26, 139, 243, 32, 223, 281, 241, 191, 107, 56, 189, 213, 99, 137, 64, 249, 129, 273, 58, 105, 34, 160, 171, 256, 61, 81, 151, 68, 127, 202, 55, 226, 195, 84, 199, 83, 167, 9, 208, 245, 261, 211, 143, 65, 166, 222, 156, 147, 10, 225, 7, 134, 250, 136, 228, 14, 112, 71, 54, 3, 62, 138, 146, 38, 270, 72, 244, 88, 254, 220, 42, 115, 118, 219, 196, 67, 135, 43, 237, 253, 218, 257, 248, 140, 45, 4, 123, 234, 247, 175, 280, 286, 5, 104, 17, 162, 188, 157, 141, 52, 174, 233, 94, 265, 76, 231, 23, 116, 120, 35, 1, 33, 90, 158, 29, 271, 154, 264, 155, 44, 255, 60, 133, 117, 204, 200, 51, 106, 190, 276, 282, 207, 47, 217, 79, 209, 69, 176, 268, 50, 161, 108, 75, 102, 78, 18, 230, 186, 201, 224, 73, 258, 85, 285, 59, 121, 100, 12, 2, 36, 86, 153, 57, 277, 110, 284, 144, 22, 262, 37, 126, 111, 184, 205, 31, 125, 193, 240, 263, 198, 48, 194, 74, 168, 89, 212, 267, 41, 187, 128, 92, 130, 93, 11, 235, 214, 179, 30, 114, 278, 236, 164, 239, 242, 16, 149, 21, 173, 169, 103, 148, 15, 178]

# ---------------------------------------------------------------- the certificate of the paper
V = {}; Ecert = {}; Tcert = {}
for line in gzip.open(CERT, 'rt'):
    f = line.split()
    if not f or f[0] == '#': continue
    if f[0] == 'v':
        c = list(map(int, f[2:8]))
        V[int(f[1])] = G.cls[(G.enc(tuple(c[0:3])), G.enc(tuple(c[3:6])))]
    elif f[0] == 'e':
        Ecert[(int(f[1]), int(f[2]))] = int(f[3])
    elif f[0] == 't':
        Tcert[(int(f[1]), int(f[2]), int(f[3]))] = int(f[4])
verts = sorted(V.values())
assert len(verts) == 271
new = {v: k for k, v in enumerate(verts)}          # G288 index -> G271 index
n = 271
adj = [[G.adj[verts[a]][verts[b]] for b in range(n)] for a in range(n)]
def key(a, b): return (a, b) if a < b else (b, a)
edges = sorted(key(new[V[a]], new[V[b]]) for (a, b) in Ecert)
assert len(edges) == sum(adj[a][b] for a in range(n) for b in range(a + 1, n)) == 8196
eidx = {e: i for i, e in enumerate(edges)}
dcert = [0] * len(edges)
for (a, b), val in Ecert.items(): dcert[eidx[key(new[V[a]], new[V[b]])]] = val
wcert = {}
for (a, b, c), val in Tcert.items(): wcert[tuple(sorted((new[V[a]], new[V[b]], new[V[c]])))] = val
assert len(wcert) == 36340

# ---------------------------------------------------------------- the group <g>
p0 = G288PERM
assert sorted(p0) == list(range(n0))
assert all(G.adj[p0[a]][p0[b]] == G.adj[a][b] for a in range(n0) for b in range(n0))
assert set(p0[v] for v in verts) == set(verts)
g = tuple(new[p0[verts[a]]] for a in range(n))
idn = tuple(range(n))
def comp(p, q): return tuple(p[q[i]] for i in range(n))
P = [idn]
for _ in range(11): P.append(comp(g, P[-1]))
assert comp(g, P[11]) == idn and all(P[m] != idn for m in range(1, 12))
for m in range(1, 12): assert all(key(P[m][u], P[m][v]) != (u, v) for (u, v) in edges)

# ---------------------------------------------------------------- orbits
lift = {}; ereps = []
for e in range(len(edges)):
    if e in lift: continue
    i = len(ereps); ereps.append(e)
    a, b = edges[e]
    for m in range(12):
        fe = eidx[key(P[m][a], P[m][b])]; assert fe not in lift; lift[fe] = (m, i)
NE = len(ereps); assert NE == 683
D = [0] * NE
for e in range(len(edges)): D[lift[e][1]] += dcert[e]
tseen = {}; treps = []
for t in sorted(wcert):
    if t in tseen: continue
    j = len(treps); treps.append(t)
    for m in range(12): tseen[tuple(sorted(P[m][v] for v in t))] = j
NT = len(treps); assert NT == 3031 and len(tseen) == 36340
W = [0] * NT
for t, val in wcert.items(): W[tseen[t]] += val
tdata = [[lift[eidx[(a, b)]], lift[eidx[(a, c)]], lift[eidx[(b, c)]]] for (a, b, c) in treps]
assert sum(D) < 3 * sum(W)
assert max(W) < 2 ** 21 and max(D) < 2 ** 32
# the edge table: edge (m, i) = g^m(rep_i)
etab = [[None] * NE for _ in range(12)]
for e, (m, i) in lift.items(): etab[m][i] = edges[e]

# ---------------------------------------------------------------- contributions and cells
# contribution code of the ordered pair (a, b) of edges of a triangle orbit with weight w:
# j + 1024 e + 16384 w + 2^36 i, where (m_a, i) and (m_b, j) are the two edges and e = m_b - m_a mod 12
PAIRS = [(0, 1), (1, 0), (0, 2), (2, 0), (1, 2), (2, 1)]
contrib = []
for r, tr in enumerate(tdata):
    for (a, b) in PAIRS:
        (ma, ia), (mb, ib) = tr[a], tr[b]
        contrib.append(ib + 1024 * ((mb + 12 - ma) % 12) + 16384 * W[r] + (ia << 36))
S = 57
GR = [(q * S, min(NE, (q + 1) * S)) for q in range((NE + S - 1) // S)]
assert len(GR) == 12
rowcodes = [[c % (1 << 36) for c in contrib if c >> 36 == i] for i in range(NE)]
C = np.zeros((12, NE, NE), dtype=np.int64)
for i in range(NE): C[0, i, i] += 2 * D[i]
for c in contrib:
    i = c >> 36; j = c % 1024; e = (c >> 10) % 16; w = (c % (1 << 36)) >> 14
    C[e, i, j] += 3 * w
for e in range(12): assert (C[e] == C[(12 - e) % 12].T).all()

# ---------------------------------------------------------------- certificates
REL = {1: [1], 2: [-1], 3: [-1, -1], 4: [-1, 0], 6: [-1, 1], 12: [-1, 0, 1, 0]}   # xi^n = sum rel[r] xi^r
def pwtab(d):
    rel = REL[d]; nd = len(rel)
    p = [[1] + [0] * (nd - 1)]
    for e in range(1, 12):
        q = p[-1]; top = q[nd - 1]
        r = [0] + q[:nd - 1]
        p.append([r[k] + top * rel[k] for k in range(nd)])
    return p
z12 = np.exp(2j * np.pi / 12)
EMB = {1: [1.0], 2: [-1.0], 3: [z12 ** 4], 4: [z12 ** 3], 6: [z12 ** 2], 12: [z12, z12 ** 5]}
SBITS = 9; s = 1 << SBITS; OFF = 1 << 23
def certificate(d):
    pw = pwtab(d); nd = len(REL[d])
    Bc = np.zeros((nd, NE, NE), dtype=np.int64)
    for e in range(12):
        for k in range(nd):
            if pw[e][k]: Bc[k] += pw[e][k] * C[e]
    chols = []
    for xi in EMB[d]:
        Bn = sum(Bc[k].astype(complex) * xi ** k for k in range(nd))
        assert np.allclose(Bn, Bn.conj().T)
        lam = np.linalg.eigvalsh(Bn).min()
        chols.append(np.linalg.cholesky(Bn - 0.5 * lam * np.eye(NE)))
    if nd == 1:
        L = [np.rint(s * chols[0].real).astype(np.int64)]
    elif nd == 2:
        xi = EMB[d][0]; z = s * chols[0]
        bb = z.imag / xi.imag; aa = z.real - bb * xi.real
        L = [np.rint(aa).astype(np.int64), np.rint(bb).astype(np.int64)]
    else:
        x1, x2 = EMB[d]
        M = np.array([[(x1 ** k).real for k in range(4)], [(x1 ** k).imag for k in range(4)],
                      [(x2 ** k).real for k in range(4)], [(x2 ** k).imag for k in range(4)]])
        Mi = np.linalg.inv(M)
        z1 = s * chols[0]; z2 = s * chols[1]
        coef = np.einsum('kr,rij->kij', Mi, np.stack([z1.real, z1.imag, z2.real, z2.imag]))
        L = [np.rint(coef[k]).astype(np.int64) for k in range(4)]
    for k in range(nd): L[k] = np.tril(L[k])
    assert max(np.abs(Lk).max() for Lk in L) < OFF
    # exact R = s^2 B - L L^* in coordinates (|entries| < 2^50, no overflow in int64)
    LL = np.zeros((nd, NE, NE), dtype=np.int64)
    for r in range(nd):
        for rp in range(nd):
            Pm = L[r] @ L[rp].T
            for k in range(nd):
                if pw[(r - rp) % 12][k]: LL[k] += pw[(r - rp) % 12][k] * Pm
    R = (s * s) * Bc - LL
    absR = np.abs(R).sum(axis=0)
    U = [[[int(absR[i, b0:b1].sum()) for i in range(a0, a1)] for (b0, b1) in GR] for (a0, a1) in GR]
    Dl = [[int(R[0, i, i]) for i in range(a0, a1)] for (a0, a1) in GR]
    for ai, (a0, a1) in enumerate(GR):
        for k in range(a1 - a0):
            assert sum(U[ai][bi][k] for bi in range(12)) <= 2 * Dl[ai][k]
    margin = min(2 * Dl[ai][k] - sum(U[ai][bi][k] for bi in range(12)) for ai, (a0, a1) in enumerate(GR) for k in range(a1 - a0))
    return L, U, Dl, margin
DIDX = {1: 0, 2: 1, 3: 2, 4: 3, 6: 4, 12: 5}
def items(d, L):
    nd = len(REL[d]); out = []
    for gi, (g0, g1) in enumerate(GR):
        lst = []
        for t in range(g1):
            x = 0; k = 0
            for j in range(g0, g1):
                for r in range(nd):
                    v = int(L[r][j, t]); assert t <= j or v == 0
                    x |= (v + OFF) << (24 * k); k += 1
            lst.append((x << 32) | (1 + t + 1024 * gi + 16384 * DIDX[d]))
        out.append(lst)
    return out

# ---------------------------------------------------------------- writing
os.makedirs(OUT, exist_ok=True)
HDR = '/-! Data of the Lean proof Fe(3,3;4) ≤ 271 (generated by `gen/gen271.py`). -/\n\n'
def write(name, body):
    with open(os.path.join(OUT, name), 'w') as f: f.write(body)
    print('wrote', name, os.path.getsize(os.path.join(OUT, name)), flush=True)
adjnat = sum(1 << (271 * u + v) for u in range(n) for v in range(n) if adj[u][v])
etnat = 0
for m in range(12):
    for i in range(NE):
        u, w = etab[m][i]; etnat |= (u | (w << 9)) << (18 * (683 * m + i))
trinat = 0
for r, tr in enumerate(tdata):
    for f, v in enumerate([tr[0][0], tr[0][1], tr[1][0], tr[1][1], tr[2][0], tr[2][1]]):
        trinat |= v << (72 * r + 12 * f)
wnat = sum(W[r] << (21 * r) for r in range(NT))
dnat = sum(D[i] << (32 * i) for i in range(NE))
write('Tables.lean', HDR + 'namespace F271\n\n'
      '/-- The adjacency matrix of G271: bit `271 u + v`. -/\n'
      f'def adjNat : Nat := {adjnat}\n\n'
      '/-- The edges `g^m · e_i` (`m < 12`, `i < 683`): 18 bits at `18 (683 m + i)` (two 9-bit vertices). -/\n'
      f'def edgeTab : Nat := {etnat}\n\n'
      '/-- The 3031 triangle orbits: six 12-bit fields `(m₁, i₁, m₂, i₂, m₃, i₃)` at `72 r`: the edges\n'
      '`g^(m + m_k) · e_(i_k)` of a triangle, for every `m`. -/\n'
      f'def triPack : Nat := {trinat}\n\n'
      '/-- The weights of the triangle orbits (21 bits each). -/\n'
      f'def wPack : Nat := {wnat}\n\n'
      '/-- The numbers of the edge orbits (32 bits each). -/\n'
      f'def dPack : Nat := {dnat}\n\nend F271\n')
cl = []
for a, (a0, a1) in enumerate(GR):
    cl.append(f'/-- The contributions of the rows `{a0}, …, {a1 - 1}` (codes `j + 1024 e + 16384 w`). -/\n'
              f'def cells{a} : List (List Nat) := [\n  ' + ',\n  '.join('[' + ', '.join(map(str, rowcodes[i])) + ']' for i in range(a0, a1)) + ']\n\n')
write('Cells.lean', HDR + 'namespace F271\n\n' + ''.join(cl) + 'end F271\n')
for d in [1, 2, 3, 4, 6, 12]:
    L, U, Dl, margin = certificate(d)
    print('d', d, 'margin', margin, flush=True)
    its = items(d, L)
    body = [f'/-- Certificate of the block d = {d}, rows `{g0}, …, {g1 - 1}`: one number for each `t < {g1}`. -/\n'
            f'def bd{d}_{gi} : List Nat := [\n  ' + ',\n  '.join(hex(x) for x in its[gi]) + ']\n\n'
            for gi, (g0, g1) in enumerate(GR)]
    write(f'Cert{d}.lean', HDR + 'namespace F271\n\n' + ''.join(body) + 'end F271\n')
    bl = []
    for a in range(12):
        for bb in range(12):
            bl.append(f'def U{d}_{a}_{bb} : List Nat := [' + ', '.join(map(str, U[a][bb])) + ']\n')
        bl.append(f'def Dl{d}_{a} : List Nat := [' + ', '.join(map(str, Dl[a])) + ']\n\n')
    write(f'Bounds{d}.lean', HDR + 'namespace F271\n\n' + ''.join(bl) + 'end F271\n')
