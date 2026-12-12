"""Generate the data files of the Lean proof Fe(3,3;4) <= 272.

Input: the certificate gr272_cert.txt.gz of the supplement of the paper (Zenodo, version 2): the graph
G272 = G288 minus a complete bipartite K_{8,8}, a number d_e for every edge and a weight w_T for every
triangle (Lemma 3).

The subgroup H' (order 64) of E = {I + 2B} that maps G272 to itself and acts freely on its edges is used
to average the certificate and to split the matrix of Lemma 3 into 64 blocks of size 129.  Nothing in the
Lean proof depends on how the data were found: the kernel checks every property that is used.

Usage (from the root of the Lean project):  python3 gen/gen272.py PATH/gr272_cert.txt.gz [OUTDIR]
Writes Tables.lean and Cert00.lean ... Cert15.lean to OUTDIR (default Folkman272/Data).
"""
import gzip, itertools, os, sys
import numpy as np
sys.set_int_max_str_digits(0)
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import g288 as G

ROOT = os.path.dirname(HERE)
CERT = sys.argv[1]
OUT = sys.argv[2] if len(sys.argv) > 2 else os.path.join(ROOT, 'Folkman272', 'Data')
n0 = G.n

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
assert len(verts) == 272
new = {v: k for k, v in enumerate(verts)}          # G288 index -> G272 index
n = 272
adj = [[G.adj[verts[a]][verts[b]] for b in range(n)] for a in range(n)]
def key(a, b): return (a, b) if a < b else (b, a)
edges = sorted(key(new[V[a]], new[V[b]]) for (a, b) in Ecert)
assert all(adj[a][b] for (a, b) in edges)
assert len(edges) == sum(adj[a][b] for a in range(n) for b in range(a + 1, n)) == 8256
eidx = {e: i for i, e in enumerate(edges)}
d = [0] * len(edges)
for (a, b), val in Ecert.items(): d[eidx[key(new[V[a]], new[V[b]])]] = val
w = {}
for (a, b, c), val in Tcert.items():
    w[tuple(sorted((new[V[a]], new[V[b]], new[V[c]])))] = val
assert len(w) == 36736

# ---------------------------------------------------------------- the group H' (order 64)
ident = tuple(range(n0))
def comp(p, q): return tuple(p[q[i]] for i in range(n0))
perms = []; seen = set()
for B in itertools.product(G.F8, repeat=4):
    tr = G.ADD[B[0]][B[3]]
    if G.red2(tr)[1:] != (0, 0): continue
    p = G.perm_of(B)
    if p in seen: continue
    seen.add(p); perms.append(p)
assert len(perms) == 512
Dset = set(range(n0)) - set(verts)
H = [p for p in perms if set(p[x] for x in Dset) == Dset]
assert len(H) == 128
Hn = [tuple(new[p[verts[a]]] for a in range(n)) for p in H]          # action on G272
idn = tuple(range(n))
def compn(p, q): return tuple(p[q[i]] for i in range(n))
stab = set(p for p in Hn for e in edges if p != idn and key(p[e[0]], p[e[1]]) == e)
basis = []; span = {idn}
for p in Hn:
    if p in span: continue
    basis.append(p); span = span | {compn(p, s) for s in span}
assert len(basis) == 7
def elem(code, bas):
    p = idn
    for k in range(len(bas)):
        if code >> k & 1: p = compn(bas[k], p)
    return p
EL = [elem(c, basis) for c in range(128)]
code_of = {p: c for c, p in enumerate(EL)}
sc = [code_of[p] for p in stab]
fs = [f for f in range(1, 128) if all(bin(f & s).count('1') % 2 == 1 for s in sc)]
assert len(fs) == 1
f = fs[0]
ker = [c for c in range(128) if bin(f & c).count('1') % 2 == 0]
kb = []; kspan = {0}
for c in ker:
    if c in kspan: continue
    kb.append(c); kspan = kspan | {c ^ s for s in kspan}
assert len(kb) == 6
EP = []
for g in range(64):
    c = 0
    for k in range(6):
        if g >> k & 1: c ^= kb[k]
    EP.append(EL[c])
assert len(set(EP)) == 64
for p in EP: assert all(adj[p[a]][p[b]] for (a, b) in edges)

# ---------------------------------------------------------------- orbits
lift = {}; ereps = []
for e in range(len(edges)):
    if e in lift: continue
    i = len(ereps); ereps.append(e)
    a, b = edges[e]
    for g in range(64):
        fe = eidx[key(EP[g][a], EP[g][b])]; assert fe not in lift; lift[fe] = (g, i)
NE = len(ereps); assert NE == 129
Dsum = [0] * NE
for e in range(len(edges)): Dsum[lift[e][1]] += d[e]
tseen = {}; treps = []
for t in sorted(w):
    if t in tseen: continue
    j = len(treps); treps.append(t)
    for g in range(64):
        tseen[tuple(sorted(EP[g][v] for v in t))] = j
NT = len(treps); assert NT == 574 and len(tseen) == 36736
Wsum = [0] * NT
for t, val in w.items(): Wsum[tseen[t]] += val
assert sum(Dsum) < 3 * sum(Wsum)
print('budget: sum D =', sum(Dsum), ' 3 sum W =', 3 * sum(Wsum), ' slack', 3 * sum(Wsum) - sum(Dsum))
tdata = []
for (a, b, c) in treps:
    tdata.append([lift[eidx[(a, b)]], lift[eidx[(a, c)]], lift[eidx[(b, c)]]])

# ---------------------------------------------------------------- packed tables
adjNat = 0
for a in range(n):
    for b in range(n):
        if adj[a][b]: adjNat |= 1 << (272 * a + b)
edgeTab = 0
for g in range(64):
    for i in range(NE):
        a, b = edges[ereps[i]]
        A, B = EP[g][a], EP[g][b]
        edgeTab |= (A + 512 * B) << (18 * (NE * g + i))
def eU(g, i): return (edgeTab >> (18 * (NE * g + i))) & 511
def eW(g, i): return (edgeTab >> (18 * (NE * g + i) + 9)) & 511
for g in range(64):
    for tr in tdata:
        vs = [(eU(g ^ k, i), eW(g ^ k, i)) for (k, i) in tr]
        S = set(x for e in vs for x in e)
        assert len(S) == 3 and all(adj[x][y] for (x, y) in vs)
triPack = 0
for r, tr in enumerate(tdata):
    flds = [tr[0][0], tr[0][1], tr[1][0], tr[1][1], tr[2][0], tr[2][1]]
    for s_, v in enumerate(flds):
        assert v < 256
        triPack |= v << (8 * (6 * r + s_))
wPack = 0
for r, val in enumerate(Wsum):
    assert 0 <= val < 2 ** 32
    wPack |= val << (32 * r)
dPack = 0
for i, val in enumerate(Dsum):
    assert 0 <= val < 2 ** 32
    dPack |= val << (32 * i)
# contributions in the order of the Lean definition `contribs`
contribs = []
for r, tr in enumerate(tdata):
    (k1, i1), (k2, i2), (k3, i3) = tr
    W_ = Wsum[r]
    contribs += [(i1, i2, k1 ^ k2, W_), (i2, i1, k1 ^ k2, W_), (i1, i3, k1 ^ k3, W_), (i3, i1, k1 ^ k3, W_),
                 (i2, i3, k2 ^ k3, W_), (i3, i2, k2 ^ k3, W_)]
cells = {}
for (i, j, k, W_) in contribs: cells.setdefault((i, j), []).append((k, W_))
assert max(len(v) for v in cells.values()) <= 2
assert all(cells.get((i, j), []) == cells.get((j, i), []) for i in range(NE) for j in range(NE))
cellRows = [0] * NE
for (i, j), lst in cells.items():
    for s_, (k, W_) in enumerate(lst):
        cellRows[i] |= ((k + 1) + 128 * W_) << (78 * j + 39 * s_)

# ---------------------------------------------------------------- blocks and certificates
chi = np.array([[(-1) ** bin(a & k).count('1') for k in range(64)] for a in range(64)], dtype=np.int64)
S_BITS = 8; s = 1 << S_BITS
OFF = 1 << 23
certs = []
worst = None
for a in range(64):
    B = np.diag(2 * np.array(Dsum, dtype=np.int64))
    for (i, j), lst in cells.items():
        for (k, W_) in lst: B[i, j] += 3 * W_ * chi[a, k]
    assert (B == B.T).all()
    lam = np.linalg.eigvalsh(B.astype(float)).min()
    assert lam > 0
    Lf = np.linalg.cholesky(B.astype(float) - 0.5 * lam * np.eye(NE))
    L = np.rint(s * Lf).astype(np.int64)
    assert np.abs(L).max() < OFF
    R = (s * s) * B - L @ L.T
    rowsum = np.abs(R).sum(axis=1)
    margin = 2 * np.diag(R) - rowsum
    assert margin.min() > 0, a
    worst = margin.min() if worst is None else min(worst, margin.min())
    rows = []
    for i in range(NE):
        N = 0
        for t in range(i + 1):
            N |= int(L[i, t] + OFF) << (24 * t)
        rows.append(N)
    certs.append(rows)
print('worst DD margin', worst)

# ---------------------------------------------------------------- Lean files
os.makedirs(OUT, exist_ok=True)
def write(name, text):
    with open(os.path.join(OUT, name), 'w') as fh: fh.write(text)
cellrows = ',\n  '.join(str(r) for r in cellRows)
write('Tables.lean', f'''/-! Data of the Lean proof Fe(3,3;4) ≤ 272 (generated by `gen/gen272.py`). -/

namespace F272

/-- The adjacency matrix of G272: bit `272 u + v`. -/
def adjNat : Nat := {adjNat}

/-- The edges `g · e_i` (`g < 64`, `i < 129`): field `129 g + i` (18 bits) is `u + 512 w`. -/
def edgeTab : Nat := {edgeTab}

/-- The 574 triangle orbits: six 8-bit fields `k1 i1 k2 i2 k3 i3` each. -/
def triPack : Nat := {triPack}

/-- The weight of each triangle orbit (32 bits each). -/
def wPack : Nat := {wPack}

/-- The number of each edge orbit (32 bits each). -/
def dPack : Nat := {dPack}

/-- The cells of row `i`: field `j` (78 bits) holds two slots of 39 bits, `(k + 1) + 128 w` or `0`. -/
def cellRows : List Nat := [
  {cellrows}]

end F272
''')
for fi in range(16):
    parts = []
    for a in range(4 * fi, 4 * fi + 4):
        body = ',\n  '.join(str(r) for r in certs[a])
        parts.append(f'/-- The rounded Cholesky factor of block {a}: row `i` has `i + 1` fields of 24 bits. -/\n'
                     f'def cert{a} : List Nat := [\n  {body}]\n')
    write(f'Cert{fi:02d}.lean', '/-! Certificates of the blocks {}–{} (generated by `gen/gen272.py`). -/\n\nnamespace F272\n\n'
          .format(4 * fi, 4 * fi + 3) + '\n'.join(parts) + '\nend F272\n')
print('written', OUT)
