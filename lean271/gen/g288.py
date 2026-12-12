"""G288 and the elementary abelian 2-group E = {I + 2B} acting on it."""
import itertools
from collections import Counter, defaultdict

def enc(c): return c[0] + 4*c[1] + 16*c[2]
def dec(n): return (n % 4, (n // 4) % 4, n // 16)
def _rmul(a, b):
    p = [0]*5
    for i in range(3):
        for j in range(3):
            p[i+j] += a[i]*b[j]
    for d in (4, 3):
        c = p[d]; p[d] = 0
        p[d-3] += c; p[d-2] += 3*c; p[d-1] += 2*c
    return (p[0] % 4, p[1] % 4, p[2] % 4)
MUL = [[enc(_rmul(dec(a), dec(b))) for b in range(64)] for a in range(64)]
ADD = [[enc(tuple((x+y) % 4 for x, y in zip(dec(a), dec(b)))) for b in range(64)] for a in range(64)]
NEG = [enc(tuple((-x) % 4 for x in dec(a))) for a in range(64)]
def sub(a, b): return ADD[a][NEG[b]]
ONE, X, TWO = 1, 4, 2
xp = [ONE]
for _ in range(7): xp.append(MUL[xp[-1]][X])
assert xp[7] == ONE
K = sorted(set(xp[:7]) | set(NEG[a] for a in xp[:7]))
KS = set(K)
units = [a for a in range(64) if any(MUL[a][b] == ONE for b in range(64))]
US = set(units)
def det(u, w): return sub(MUL[u[0]][w[1]], MUL[u[1]][w[0]])
def smul(r, u): return (MUL[r][u[0]], MUL[r][u[1]])
vecs = [(a, b) for a in range(64) for b in range(64) if a in US or b in US]
cls = {}; reps = []
for u in vecs:
    if u in cls: continue
    orb = set(smul(k, u) for k in K)
    for v in orb: cls[v] = len(reps)
    reps.append(min(orb))
n = len(reps); assert n == 288
# relabel: sort reps so that numbering is canonical (by the min vector)
order = sorted(range(n), key=lambda i: reps[i])
reps = [reps[i] for i in order]
cls = {}
for i, u in enumerate(reps):
    for k in K: cls[smul(k, u)] = i
adj = [[det(reps[i], reps[j]) in KS for j in range(n)] for i in range(n)]
nb = [set(j for j in range(n) if adj[i][j]) for i in range(n)]
edges = [(i, j) for i in range(n) for j in sorted(nb[i]) if i < j]
eid = {}
for e, (i, j) in enumerate(edges): eid[(i, j)] = e; eid[(j, i)] = e
tris = [(i, j, k) for (i, j) in edges for k in sorted(nb[i] & nb[j]) if k > j]
assert len(edges) == 9216 and len(tris) == 43008

# F_8 lifted to R: elements with coefficients in {0,1}
F8 = [enc((a, b, c)) for c in range(2) for b in range(2) for a in range(2)]   # index t -> ring element (bits of t)
def red2(a): return tuple(x % 2 for x in dec(a))
# matrices B over F_8 with tr B in F_2, mod B ~ B + I ; group element acts v -> v + 2 B v
def act(B, u):
    b11, b12, b21, b22 = B
    t1 = ADD[MUL[b11][u[0]]][MUL[b12][u[1]]]
    t2 = ADD[MUL[b21][u[0]]][MUL[b22][u[1]]]
    return (ADD[u[0]][MUL[TWO][t1]], ADD[u[1]][MUL[TWO][t2]])
def perm_of(B):
    return tuple(cls[act(B, reps[i])] for i in range(n))
