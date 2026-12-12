"""Generate the data files of the Lean proof Fe(3,3;4) <= 288.

All data are packed into natural-number literals.  Nothing in the Lean proof depends on how the data were
found: the kernel checks every property that is used.
"""
import itertools, sys, os
sys.set_int_max_str_digits(0)
import numpy as np
import g288 as G

OUT = sys.argv[1] if len(sys.argv) > 1 else 'out'
os.makedirs(OUT, exist_ok=True)
n = G.n
adj = G.adj
edges, eid = G.edges, G.eid

# ---------------------------------------------------------------- the 2-group E' (order 256)
def comp(p, q): return tuple(p[q[i]] for i in range(n))
ident = tuple(range(n))
# matrices I + 2B, B over F_8 with tr B in F_2, modulo B ~ B + I
perms = []; seen = set()
for B in itertools.product(G.F8, repeat=4):
    tr = G.ADD[B[0]][B[3]]
    if G.red2(tr)[1:] != (0, 0): continue
    p = G.perm_of(B)
    if p in seen: continue
    seen.add(p); perms.append(p)
assert len(perms) == 512
for p in perms: assert all(adj[p[i]][p[j]] for (i, j) in edges)
def eimg(p, e):
    i, j = edges[e]; return eid[(p[i], p[j])]
# stabilizers of edges; choose a basis such that every stabilizer element has odd code
stab = set()
for e in range(len(edges)):
    for p in perms:
        if p != ident and eimg(p, e) == e: stab.add(p)
# index-2 subgroup avoiding all stabilizer elements: pick a basis b0..b8 greedily, then test functionals
basis = []; span = {ident}
for p in perms:
    if p in span: continue
    basis.append(p); span = span | {comp(p, s) for s in span}
assert len(basis) == 9
def elem(code, bas):
    p = ident
    for k in range(len(bas)):
        if code >> k & 1: p = comp(bas[k], p)
    return p
EL = [elem(c, basis) for c in range(512)]
code_of = {p: c for c, p in enumerate(EL)}
stab_codes = [code_of[p] for p in stab]
# find a functional f (9-bit vector) with f.s = 1 for all stabilizer codes
f = next(f for f in range(1, 512) if all(bin(f & s).count('1') % 2 == 1 for s in stab_codes))
# kernel of f has a basis of 8 elements
ker = [c for c in range(512) if bin(f & c).count('1') % 2 == 0]
kb = []; kspan = {0}
for c in ker:
    if c in kspan: continue
    kb.append(c); kspan = kspan | {c ^ s for s in kspan}
assert len(kb) == 8
EP = []
for g in range(256):
    c = 0
    for k in range(8):
        if g >> k & 1: c ^= kb[k]
    EP.append(EL[c])
# free action of E' on edges: orbit representatives and the lift e -> (g, i)
lift = {}; ereps = []
for e in range(len(edges)):
    if e in lift: continue
    i = len(ereps); ereps.append(e)
    for g in range(256):
        fimg = eimg(EP[g], e); assert fimg not in lift; lift[fimg] = (g, i)
assert len(ereps) == 36 and len(lift) == 9216
# triangle orbits
tseen = set(); treps = []
for t in G.tris:
    if t in tseen: continue
    treps.append(t)
    for g in range(256):
        tseen.add(tuple(sorted(EP[g][v] for v in t)))
assert len(treps) == 168
tdata = []
for (a, b, c) in treps:
    tdata.append([lift[eid[(a, b)]], lift[eid[(a, c)]], lift[eid[(b, c)]]])

# ---------------------------------------------------------------- packed tables
adjNat = 0
for u in range(n):
    for v in range(n):
        if adj[u][v]: adjNat |= 1 << (288 * u + v)
edgeTab = 0
for g in range(256):
    for i in range(36):
        u, w = edges[ereps[i]]
        U, W = EP[g][u], EP[g][w]
        edgeTab |= (U + 512 * W) << (18 * (36 * g + i))
# sanity: lifted triangles are triangles
def eU(g, i): return (edgeTab >> (18 * (36 * g + i))) & 511
def eW(g, i): return (edgeTab >> (18 * (36 * g + i) + 9)) & 511
for g in range(256):
    for tr in tdata:
        vs = [(eU(g ^ k, i), eW(g ^ k, i)) for (k, i) in tr]
        S = set(x for e in vs for x in e)
        assert len(S) == 3 and all(adj[x][y] for (x, y) in vs)
triPack = 0
for r, tr in enumerate(tdata):
    flds = [tr[0][0], tr[0][1], tr[1][0], tr[1][1], tr[2][0], tr[2][1]]
    for s, v in enumerate(flds):
        triPack |= v << (8 * (6 * r + s))
# cells: (i, j) -> list of k (at most 2), 18 bits per cell: two 9-bit fields holding k + 1 (0 = empty)
cells = {}
for tr in tdata:
    for p in range(3):
        for q in range(3):
            if p == q: continue
            (kp, ip), (kq, iq) = tr[p], tr[q]
            cells.setdefault((ip, iq), []).append(kp ^ kq)
assert max(len(v) for v in cells.values()) <= 2
cellPack = 0
for (i, j), ks in cells.items():
    for s, k in enumerate(ks):
        cellPack |= (k + 1) << (18 * (36 * i + j) + 9 * s)
parTab = sum(1 << x for x in range(256) if bin(x).count('1') % 2)

def chi(a, k): return -1 if bin(a & k).count('1') % 2 else 1
def block(a):
    B = np.zeros((36, 36), dtype=np.int64)
    for i in range(36): B[i, i] = 37
    for (i, j), ks in cells.items():
        for k in ks: B[i, j] += 4 * chi(a, k)
    return B
S = 1024; EPS = 0.37
certs = []
worst = 1e9
for a in range(256):
    B = block(a)
    Ch = np.linalg.cholesky(B.astype(float) - EPS * np.eye(36))
    L = np.rint(S * Ch).astype(np.int64)
    R = S * S * B - L @ L.T
    absR = np.abs(R)
    marg = 4 * np.diag(R) - absR.sum(axis=1) - absR.sum(axis=0)
    worst = min(worst, marg.min())
    assert marg.min() > 0
    assert np.abs(L).max() < 32768
    packed = 0; pos = 0
    for i in range(36):
        for j in range(i + 1):
            packed |= (int(L[i, j]) + 32768) << (16 * pos); pos += 1
    certs.append(packed)
print("worst DD margin", worst)

def wr(name, text):
    open(os.path.join(OUT, name), 'w').write(text)
hdr = "/- Generated by gen_data.py.  Packed data; every property that the proof uses is checked by the kernel. -/\n"
wr('Tables.lean', hdr + "namespace F288\n\n"
   + "/-- Adjacency of G288: bit `288 * u + v` is set iff `u ~ v`. -/\n"
   + f"def adjNat : Nat := {adjNat}\n\n"
   + "/-- Edge table: field `36 * g + i` (18 bits) holds the edge `g . e_i` as `u + 512 * w`. -/\n"
   + f"def edgeTab : Nat := {edgeTab}\n\n"
   + "/-- 168 triangle orbits: six 8-bit fields `k1 i1 k2 i2 k3 i3` each. -/\n"
   + f"def triPack : Nat := {triPack}\n\n"
   + "/-- Cells of the block matrices: field `36 * i + j` (18 bits) holds up to two group elements `k + 1`. -/\n"
   + f"def cellPack : Nat := {cellPack}\n\n"
   + "/-- Parity table: bit `x` is set iff `x` has an odd number of one bits (`x < 256`). -/\n"
   + f"def parTab : Nat := {parTab}\n\nend F288\n")
NF = 16
for fi in range(NF):
    body = hdr + "namespace F288\n\n"
    for a in range(16 * fi, 16 * fi + 16):
        body += f"/-- Rounded Cholesky factor for block {a} (scale 1024), 16-bit fields with offset 32768. -/\n"
        body += f"def cert{a} : Nat := {certs[a]}\n\n"
    body += "end F288\n"
    wr(f'Cert{fi:02d}.lean', body)
import json
json.dump(dict(ereps=[edges[e] for e in ereps], tdata=tdata, kb=kb, f=f), open(os.path.join(OUT, 'meta.json'), 'w'))
print("written", OUT)
