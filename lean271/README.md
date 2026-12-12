# Kernel-checked Lean proofs that F_e(3,3;4) ≤ 271 (and ≤ 272, ≤ 288)

This Lean 4 project proves, with Mathlib, that there is a graph on 271 vertices that contains no K4
and in which every coloring of the edges with two colors has a monochromatic triangle.  So the edge
Folkman number F_e(3,3;4) is at most 271.  It also contains two separate, simpler proofs of the bounds
272 and 288.

The graphs come from the paper "The edge Folkman number F_e(3,3;4) is at most 271" (S. Dhir, Zenodo,
doi:10.5281/zenodo.24985150).  G288 is the determinant graph over the Galois ring GR(4,3), G272 is
G288 minus a complete bipartite graph K_{8,8}, and G271 is G288 minus 17 vertices.  The 288 proof uses
the uniform certificate of the paper (Lemma 3 with all weights equal, ratio 0.971); the 272 and 271
proofs use the certificates of the paper for G272 and G271 (`gr288/gr272_cert.txt.gz` and
`gr288/gr271_cert.txt.gz` in its supplement), averaged over a group of order 64 and a cyclic group of
order 12.

Every computation in the three proofs is carried out by the Lean kernel (`decide +kernel` and
`decide`).  There is no `native_decide`, no `sorry` and no axiom beyond the three standard ones.

## The theorems

`Folkman271/Main.lean`:

```lean
theorem fe334_le_271 : ∃ G : SimpleGraph (Fin 271), G.CliqueFree 4 ∧
    ∀ c : Sym2 (Fin 271) → Bool, ∃ a b d : Fin 271, G.Adj a b ∧ G.Adj a d ∧ G.Adj b d ∧
      c s(a, b) = c s(a, d) ∧ c s(a, b) = c s(b, d)
```

`Folkman272/Main.lean` and `Folkman288/Main.lean` prove `fe334_le_272` and `fe334_le_288`, the same
statement with 272 and 288 in place of 271.

`SimpleGraph`, `CliqueFree`, `Sym2` and `s(a, b)` (the unordered pair) are Mathlib's.  A coloring `c`
gives a color to every unordered pair of vertices; only its values on the edges matter.  The statement
does not mention any data of the proof: the graph is only the witness for `∃ G`.

Each `Main.lean` also proves three equivalent forms, so the statement can be read in whichever way is
most familiar (here for 271; the 272 and 288 forms are named the same way):

| Theorem | Colorings are |
|---|---|
| `fe334_le_271_symm` | symmetric functions `χ : Fin 271 → Fin 271 → Bool`, as in `ArrowsOn` of the Lean proof of Lemma 3 in the supplement of the paper |
| `fe334_le_271_edgeSet` | functions `G.edgeSet → Bool` on the edges only |
| `fe334_le_271_sup` | (no colorings) whenever `G = H₁ ⊔ H₂`, one of `H₁`, `H₂` contains a triangle |

## Axioms

`Folkman271/Audit.lean`, `Folkman272/Audit.lean` and `Folkman288/Audit.lean` are part of the build.
They fail the build if any of the twelve theorems depends on an axiom other than `propext`,
`Classical.choice` and `Quot.sound`, and print

```
fe334_le_271 depends only on the axioms [propext, Classical.choice, Quot.sound]
'fe334_le_271' depends on axioms: [propext, Classical.choice, Quot.sound]
```

(and the same lines for 272 and 288 and for the other forms).  In particular `Lean.ofReduceBool` (the axiom
behind `native_decide`), `Lean.trustCompiler` and `sorryAx` do not occur.

## Building

Requirements: elan (it installs Lean 4.36.0 from `lean-toolchain`), git, and about 3 GB of disk for
Mathlib.  Mathlib is pinned to `v4.36.0` (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) in
`lake-manifest.json`.

```
lake exe cache get     # downloads compiled Mathlib (optional: otherwise Mathlib is built from source)
lake build             # all three proofs; `lake build Folkman271` (or 272, 288) builds one
```

If `lake exe cache get` cannot reach the Mathlib cache, `lake build` first compiles the needed part of
Mathlib (about 2,400 files) from source, which takes much longer.

With Mathlib built, on a machine with 4 cores and 16 GB of memory, a clean `lake build` of the 288 and
272 proofs took 12 minutes (about 47 minutes of CPU time: 26 for the 272 proof, 21 for the 288 proof),
and a clean `lake build Folkman271` took 10 minutes (39 minutes of CPU time).  No single Lean process
needed more than 2.6 GB of memory (the most memory in use at any time during the 271 build was
8.7 GB), so four parallel jobs fit in 16 GB.  Most of the time is the kernel checking the computations:

| Check | CPU time |
|---|---|
| 271: 864 tile checks of the six block certificates (`Folkman271/Checks/T*.lean`) | 34 min |
| 271: cell table (`Folkman271/Checks/Cells0.lean` … `Cells5.lean`) | 115 s |
| 271: data files (`Folkman271/Data/`, 19 MB) | 74 s |
| 271: K4 test (`Folkman271/Checks/K4a.lean`, `K4b.lean`) | 37 s |
| 271: lifted triangles (`Folkman271/Checks/Tri0.lean` … `Tri3.lean`) | 36 s |
| 271: symmetry, loops, triangle table, budget (`Folkman271/Checks/Basic.lean`) | 8 s |
| 271: the proof files (`Packing`, `TileSpec`, `Rows`, `Cyclo`, `Blocks`, `PSD`, `Decomp`, …) | 30 s |
| 272: 64 block certificates (16 files `Folkman272/Blocks/BlockNN.lean`, 8 theorems each) | 16 × 87 s |
| 272: cell table (`Folkman272/Checks/Cells.lean`) | 60 s |
| 272: K4 test (`Folkman272/Checks/K4a.lean`, `K4b.lean`) | 32 s + 11 s |
| 272: lifted triangles (`Folkman272/Checks/Tri.lean`) | 22 s |
| 272: symmetry; triangle table, cell symmetry, characters, budget (`Checks/Sym.lean`, `Checks/Basic.lean`) | 8 s + 7 s |
| 288: 256 block certificates (16 files `Folkman288/Blocks/BlockNN.lean`) | 16 × 71 s |
| 288: K4 test (`Folkman288/Checks/K4a.lean`, `K4b.lean`) | 38 s + 13 s |
| 288: lifted triangles (`Folkman288/Checks/Tri.lean`) | 25 s |
| 288: characters (`Folkman288/Checks/Orth.lean`) | 12 s |
| 288: symmetry of the adjacency matrix (`Folkman288/Checks/Sym.lean`) | 9 s |
| 288: cell table (`Folkman288/Checks/Cells.lean`) | 5 s |

The kernel keeps every intermediate result of a computation until the theorem that started it is
finished, so the large checks are split into many small theorems; one undivided K4 check needed 6 GB.
A Lean process also keeps much of that memory until it exits, so the largest checks of the 271 proof
are split into many small files (a file with all 12 tiles of a row group of the d = 12 certificate
needed 4.8 GB).

Lake prints the warning "imports `Mathlib…` from package `mathlib`, which is designed for use with the
module system" for every file that imports Mathlib.  It is harmless.

## How the 288 proof works

Write m = 9,216 for the number of edges of G288 and t = 43,008 for its number of triangles (14 on every
edge).

1. **The graph** (`Defs.lean`, `Graph.lean`, `Checks/Sym.lean`, `Checks/Irrefl.lean`, `Checks/K4*.lean`).
   G288 is given by its adjacency matrix, packed into one natural number (`Data/Tables.lean`).  The
   kernel checks that the matrix is symmetric with zero diagonal, and that for every edge uv and every
   common neighbor w of u and v, the neighborhoods of u, v, w have no common vertex.  This gives
   `G288_cliqueFree : G288.CliqueFree 4`.

2. **Coordinates and triangles** (`Checks/Tri.lean`).  The data list 36 edges e_0, …, e_35 and, for
   each of the 256 elements g of the group (Z/2)^8 (coded as the numbers below 256, with bitwise xor),
   the edges g·e_i, so that the pairs (g, i) give 9,216 coordinates.  They also list 168 triangle
   orbits; an orbit t consists of three pairs (k1, i1), (k2, i2), (k3, i3).  The kernel checks that for
   every g < 256 and every orbit t, the edges g·k1·e_i1, g·k2·e_i2, g·k3·e_i3 are the three edges of a
   triangle of G288.  That gives 256 · 168 = 43,008 triangles of G288.

3. **The quadratic form** (`Decomp.lean`).  For x : (g, i) ↦ ℤ let

       Q(x) = 37 · Σ_{g,i} x(g,i)² + 8 · Σ_{g,t} (x₁x₂ + x₁x₃ + x₂x₃),

   where x₁, x₂, x₃ are the coordinates of the three edges of the lifted triangle g·t.

4. **The coloring argument** (`Arrows.lean`).  Suppose a coloring has no monochromatic triangle and put
   x(g,i) = ±1 according to the color of the edge g·e_i.  Then x(g,i)² = 1, and on every lifted
   triangle the three signs are not all equal, so x₁x₂ + x₁x₃ + x₂x₃ = −1.  Hence

       Q(x) = 37 · 9,216 − 8 · 43,008 = −3,072 < 0.

   This only uses step 2.  It does not need that the pairs (g, i) run through each edge exactly once or
   that the lifted triangles are distinct: Q is a sum over the index sets, and every term is computed
   from the checked tables.

5. **Q is positive semidefinite** (`Fourier.lean`, `Decomp.lean`, `PSD.lean`, `Blocks/`).  With the
   characters χ_a(k) = (−1)^{popcount(a AND k)} of (Z/2)^8 and x̂(a,i) = Σ_g χ_a(g) x(g,i), Parseval's
   identity gives

       256 · Q(x) = Σ_{a<256} x̂(a,·)ᵀ B_a x̂(a,·),

   where B_a = 37 I + 4 C_a is an integer 36 × 36 matrix, C_a(i,j) being a sum of at most two values
   χ_a(k) (the table `cell`, checked against the triangle orbits in `Checks/Cells.lean`).  Each B_a is
   shown positive semidefinite by a certificate: an integer lower-triangular matrix L (the rounded
   Cholesky factor of 2^20 (B_a − 0.37 I)) such that R = 2^20 B_a − L Lᵀ satisfies
   Σ_j |R_ij| + Σ_j |R_ji| ≤ 4 R_ii for every i.  `PSD.lean` proves that this condition makes R positive
   semidefinite, so 2^20 B_a = L Lᵀ + R is too.  The kernel checks all 256 certificates
   (`Blocks/Block00.lean` … `Block15.lean`).

   Steps 3 to 5 together say that the triangle–edge matrix N of G288 (N_ef = 1 when the edges e, f lie
   in a common triangle) satisfies 9.25 I + N ⪰ 0.  In fact the least eigenvalue of N is
   −6 − 4 cos(2π/9) = −9.0642, and 9.25 < 2t/m = 9.3333; 9.0642/9.3333 = 0.971 is the ratio of the
   paper.

Steps 4 and 5 contradict each other, so every coloring has a monochromatic triangle.

## How the 272 proof works

The 272 proof (`Folkman272/`) has the same five steps; the differences are the following.  It reuses the
generic parts of the 288 proof (`fld`, `chi` and the parity table, `dd_psd` and the multiplicativity of
the characters); everything that concerns G272 is checked separately.

1. **The graph.**  G272 has 8,256 edges and 36,736 triangles; its degrees are 60 to 64.  The checks are
   the same as for G288 (`Folkman272/Checks/Sym.lean`, `Checks/K4*.lean`, `Graph.lean`).

2. **Coordinates and triangles.**  A group of order 64, (Z/2)^6, maps G272 to itself and acts freely on
   its edges.  The data list 129 edges e_0, …, e_128 and their images g·e_i (g < 64), which give
   64 · 129 = 8,256 coordinates, and 574 triangle orbits; the kernel checks that the 64 · 574 = 36,736
   lifted triangles are triangles of G272 (`Checks/Tri.lean`).  As for 288, no fact about the group is
   used.

3. **The quadratic form with weights** (`Decomp.lean`).

       Q(x) = Σ_{g,i} d_i x(g,i)² + 3 · Σ_{g,r} w_r (x₁x₂ + x₁x₃ + x₂x₃),

   where d_i is the sum of the numbers d_e of the certificate of the paper over the edge orbit i, and
   w_r the sum of its weights w_T over the triangle orbit r (that is, the certificate averaged over the
   group, times 64; the certificate is in units of 10⁻⁵).

4. **The coloring argument** (`Arrows.lean`).  A coloring without monochromatic triangle gives

       Q(x) = 64 · (Σ_i d_i − 3 Σ_r w_r) = 64 · (11,020,795,912 − 11,020,800,099) < 0.

   The two sums are Σ_e d_e and 3 Σ_T w_T of the certificate of the paper; the kernel checks the
   inequality (`budgetCheck`).

5. **Q is positive semidefinite** (`Fourier.lean`, `Decomp.lean`, `PSD.lean`, `Blocks/`).  The Fourier
   transform over (Z/2)^6 gives 128 · Q(x) = Σ_{a<64} x̂(a,·)ᵀ B_a x̂(a,·) with integer 129 × 129 matrices

       B_a(i,j) = 2 d_i [i = j] + 3 Σ_{(k,w) ∈ cell(i,j)} w χ_a(k),

   where a cell holds at most two pairs (k, w) (`Checks/Cells.lean`; `Checks/Basic.lean` checks that
   the cell table is symmetric).  Each B_a has a certificate: an integer lower-triangular matrix L, the
   rounded Cholesky factor of 2^16 (B_a − λ/2 · I) with λ the least eigenvalue of B_a, such that
   R = 2^16 B_a − L Lᵀ satisfies Σ_j |R_ij| ≤ 2 R_ii for every row (R is symmetric).  The smallest
   margin 2 R_ii − Σ_j |R_ij| over all blocks is 15,129,168,277.

   The kernel computes much faster with natural numbers than with integers, so the block check uses
   natural numbers only.  L is stored as D = L + 2^23 (24 bits per entry).  Row i of D Dᵀ is computed
   as one number Σ_t D(i,t) · V_t, where V_t = Σ_j D(j,t) · 2^{64j} is column t packed into one number;
   the digits of the result in base 2^64 are the entries of D Dᵀ, which are below 2^55, so there are no
   carries.  Then L Lᵀ = D Dᵀ − 2^23 (S_i + S_j) + 129 · 2^46 with the row sums S of D, and |P − Q| is
   computed as (P ∸ Q) + (Q ∸ P).  `PSD.lean` proves each of these identities.  One block takes
   about 23 s of kernel time (two theorems, rows 0–64 and 65–128).

## How the 271 proof works

The 271 proof (`Folkman271/`) follows the 272 proof; the differences are the following.  Its group is
cyclic of order 12, so the blocks are complex Hermitian matrices and the certificates have entries in
rings of cyclotomic integers.  It reuses only four small definitions of the 288 proof (`fld`, the
triangle record `Tri`, `samePair`, `third`); everything else is proved or checked separately.

1. **The graph.**  G271 is G288 minus 17 vertices (the graph of the bound 271 in the paper).  It has
   8,196 edges and 36,340 triangles; its degrees are 59 to 64.  The checks are the same as for G288
   (`Folkman271/Checks/Basic.lean`, `Checks/K4*.lean`, `Graph.lean`).

2. **Coordinates and triangles.**  An automorphism g of G288 of order 12 maps G271 to itself, and none
   of g, g², …, g¹¹ fixes an edge.  The data list 683 edges e_0, …, e_682 and their images g^m·e_i
   (m < 12), which give 12 · 683 = 8,196 coordinates, and 3,031 triangle orbits; the kernel checks that
   the 12 · 3,031 = 36,372 lifted triangles are triangles of G271 (`Checks/Tri*.lean`).  (Four orbits
   consist of 4 triangles fixed by g⁴, which therefore occur three times in this list; nothing below
   needs the lifted triangles to be distinct.)  The group is coded as the numbers 0, …, 11 with
   addition mod 12, and as before no fact about it is used.

3. **The quadratic form with weights** (`Decomp.lean`).

       Q(x) = Σ_{m,i} d_i x(m,i)² + 3 · Σ_{m,r} w_r (x₁x₂ + x₁x₃ + x₂x₃),

   where d_i is the sum of the numbers d_e of the certificate of the paper for G271 over the edge
   orbit i, and w_r the sum of its weights w_T over the distinct triangles of the orbit r.

4. **The coloring argument** (`Arrows.lean`).  A coloring without monochromatic triangle gives

       Q(x) = 12 · (Σ_i d_i − 3 Σ_r w_r) = 12 · (10,901,994,965 − 10,901,999,103) < 0.

   The two sums are Σ_e d_e and 3 Σ_T w_T of the certificate of the paper; the kernel checks the
   inequality (`budgetCheck`).

5. **Q is positive semidefinite** (`Cyclo.lean`, `Blocks.lean`, `PSD.lean`, `Decomp.lean`).  Let
   ζ = (√3 + i)/2, a primitive 12th root of unity, and x̂(k,i) = Σ_m ζ^{km} x(m,i).  Parseval's
   identity over Z/12 gives

       24 · Q(x) = Σ_{k<12} x̂(k,·)* B_k x̂(k,·)

   with complex Hermitian 683 × 683 matrices

       B_k(i,j) = 2 d_i [i = j] + 3 Σ_{(e,w) ∈ cell(i,j)} w ω_k^e,   ω_k = ζ^{−k},

   where the cell of (i, j) holds a pair (e, w) for every ordered pair of edges (m_a, i), (m_b, j) of a
   triangle orbit with weight w, and e = m_b − m_a mod 12 (`Data/Cells.lean`, checked against the
   triangle orbits in `Checks/Cells*.lean`).  B_k depends only on ω_k, whose order d divides 12.  For
   each d ∈ {1, 2, 3, 4, 6, 12} one certificate covers every k for which ω_k has order d (for d = 12:
   k = 1, 5, 7, 11).  It is written in the coordinates of Z[ξ], ξ a primitive d-th root of unity, with
   the basis 1, ξ, …, ξ^{n−1} (n = 1, 1, 2, 2, 2, 4), so every entry is a vector of n integers.  The
   certificate is a lower-triangular matrix L with entries in Z[ξ], obtained from the rounded Cholesky
   factors of 2^9 (B − λ/2 · I) in the embeddings of Z[ξ] (λ the least eigenvalue), and
   R = 2^18 B − L L* (computed exactly in coordinates) must satisfy

       Σ_j Σ_m |R_m(i,j)| ≤ 2 R_0(i,i)   for every row i,

   where R_m(i,j) is the coordinate m of R(i,j).  `PSD.lean` proves that a Hermitian matrix with this
   property is positive semidefinite in every embedding (it uses only |ω| = 1 and |Re ω^m| ≤ 1), so
   2^18 B_k = L L* + R is too.  The smallest margin 2 R_0(i,i) − Σ_j Σ_m |R_m(i,j)| over the six
   certificates is 2,088,542,466 (for d = 12; it is above 3.1 · 10⁹ for the other five).

   The square root of 3 is defined as the least upper bound of {x : x² ≤ 3}, so Mathlib's `Real.sqrt`
   and its analysis are not needed; ζ⁴ = ζ² − 1 is proved from the definition, and the coordinates of
   ζ^e and of ω_k^e are checked by `decide` (`Cyclo.lean`).

   The kernel checks of the certificates again use natural numbers only.  The coordinates of L are
   stored with the offset 2^23 (24 bits each), the rows of each certificate are split into 12 groups
   of 57 (so there are 6 · 144 = 864 tiles), and a product in Z[ξ] is computed as the correlation of
   two coordinate vectors, packed with base 2^64 digits.  `Packing.lean`, `TileSpec.lean` and
   `Rows.lean` prove that the checked numbers are the coordinates of R and give the row condition
   above.

## Files

| File | Contents |
|---|---|
| `Folkman271/Main.lean` | the main theorem `fe334_le_271` and its three equivalent forms |
| `Folkman271/Audit.lean` | the axiom check |
| `Folkman271/Defs.lean`, `Tile.lean` | the computable definitions that the kernel evaluates (pure Lean, no Mathlib) |
| `Folkman271/Data/Tables.lean` | adjacency matrix, edge table, triangle orbits, numbers d_i and weights w_r |
| `Folkman271/Data/Cells.lean` | the cell table |
| `Folkman271/Data/Cert1.lean` … `Cert12.lean` | the six certificates L (d = 1, 2, 3, 4, 6, 12) |
| `Folkman271/Data/Bounds1.lean` … `Bounds12.lean`, `Index.lean` | the row bounds of the tiles; the index of the data |
| `Folkman271/Checks/*.lean` | the kernel checks of the graph, the tables, the budget and the 864 tiles |
| `Folkman271/Graph.lean` | G271 as a Mathlib `SimpleGraph` and its K4-freeness |
| `Folkman271/Packing.lean`, `TileSpec.lean`, `Rows.lean` | packed arithmetic; the tile checks give the row condition on R |
| `Folkman271/Cyclo.lean` | √3, ζ, the roots ω_k and the coordinates of their powers |
| `Folkman271/Blocks.lean` | the blocks B_k, their entries in coordinates, L L* and R |
| `Folkman271/PSD.lean` | the row condition and Gram matrices give positive semidefinite blocks |
| `Folkman271/Decomp.lean` | the weighted form Q, Parseval's identity over Z/12, the decomposition into 12 blocks |
| `Folkman271/Arrows.lean` | the coloring argument |
| `Folkman272/Main.lean` | the main theorem `fe334_le_272` and its three equivalent forms |
| `Folkman272/Audit.lean` | the axiom check |
| `Folkman272/Defs.lean` | the computable definitions that the kernel evaluates (pure Lean, no Mathlib) |
| `Folkman272/Data/Tables.lean` | adjacency matrix, edge table, triangle orbits, weights d_i and w_r, cell table |
| `Folkman272/Data/Cert00.lean` … `Cert15.lean` | the 64 rounded Cholesky factors |
| `Folkman272/Checks/*.lean` | the kernel checks of the graph, the tables and the budget |
| `Folkman272/Blocks/*.lean` | the kernel checks of the 64 certificates; `All.lean` collects them |
| `Folkman272/Graph.lean` | G272 as a Mathlib `SimpleGraph` and its K4-freeness |
| `Folkman272/PSD.lean` | packed arithmetic, Gram matrices, positive semidefiniteness of the blocks |
| `Folkman272/Fourier.lean` | characters of (Z/2)^6 and Parseval's identity |
| `Folkman272/Decomp.lean` | the weighted form Q and its decomposition into the 64 blocks |
| `Folkman272/Arrows.lean` | the coloring argument |
| `Folkman288/Main.lean` | the main theorem `fe334_le_288` and its three equivalent forms |
| `Folkman288/Audit.lean` | the axiom check |
| `Folkman288/Defs.lean` | the computable definitions that the kernel evaluates (pure Lean, no Mathlib) |
| `Folkman288/Data/Tables.lean` | adjacency matrix, edge table, triangle orbits, cell table, parity table |
| `Folkman288/Data/Cert00.lean` … `Cert15.lean` | the 256 rounded Cholesky factors |
| `Folkman288/Checks/*.lean` | the kernel checks of the graph and the tables |
| `Folkman288/Blocks/*.lean` | the kernel checks of the 256 certificates; `All.lean` collects them |
| `Folkman288/Graph.lean` | G288 as a Mathlib `SimpleGraph` and its K4-freeness |
| `Folkman288/PSD.lean` | diagonal dominance implies positive semidefiniteness |
| `Folkman288/Fourier.lean` | characters of (Z/2)^8 and Parseval's identity |
| `Folkman288/Decomp.lean` | the form Q and its decomposition into the 256 blocks |
| `Folkman288/Arrows.lean` | the coloring argument |
| `gen/g288.py`, `gen/gen_data.py` | build G288 from GR(4,3), the group, the orbits and the certificates, and write `Folkman288/Data/` |
| `gen/gen272.py` | read the certificate of the paper for G272, find the group, average, and write `Folkman272/Data/` |
| `gen/gen271.py` | read the certificate of the paper for G271, average it over the cyclic group, compute the six certificates, and write `Folkman271/Data/` (except `Index.lean`) |
| `gen/gen_lean.py`, `gen/gen_lean272.py`, `gen/gen_lean271.py` | write the split check files (`Checks/`, `Blocks/`; for 271 also `Data/Index.lean`) |
| `gen/nanoda_config.json`, `gen/nanoda_config_272.json`, `gen/nanoda_config_271.json` | configurations for the nanoda checks below |

Nothing in the proofs depends on how the data were found: every property that is used is checked by
the kernel.  To regenerate the data (Python 3 with numpy):

* 288: `python3 gen/gen_data.py out`, copy `out/*.lean` to `Folkman288/Data/`, then
  `python3 gen/gen_lean.py`;
* 272: `python3 gen/gen272.py PATH/gr272_cert.txt.gz` (the file from the supplement of the paper; it
  writes `Folkman272/Data/`), then `python3 gen/gen_lean272.py`;
* 271: `python3 gen/gen271.py PATH/gr271_cert.txt.gz` (it writes `Folkman271/Data/`), then
  `python3 gen/gen_lean271.py` (it writes `Folkman271/Data/Index.lean` and `Folkman271/Checks/`).

The generators reproduce the files in `Data/` byte for byte (for 271 also every file in `Checks/`).

## Independent checks

The 271 proof:

* `lake env leanchecker --fresh Folkman271` replays every declaration that the 271 proof depends on
  through the kernel, starting from an empty environment: passed in 42 minutes (largest memory
  3.7 GB).
* nanoda 0.4.17 checked an export of `fe334_le_271` and everything it depends on (14,685 declarations;
  export made with `lake env leanexport Folkman271.Main -- fe334_le_271`, 103.1 MB), allowing only the
  axioms `propext`, `Classical.choice` and `Quot.sound`: no errors, 61 minutes (largest memory 1.2 GB).
  It printed the statement back exactly as above.

The 288 proof:

* `lake env leanchecker --fresh Folkman288` replays every declaration that the project depends on
  (Lean's core library, the imported part of Mathlib and this project) through the kernel, starting
  from an empty environment: passed in 23 minutes (largest memory 3.5 GB).
* [nanoda](https://github.com/ammkrn/nanoda_lib) 0.4.17 (`bin/nanoda_bin` of the Lean 4.36.0 release),
  a second kernel written independently in Rust, checked an export of `fe334_le_288` and everything it
  depends on (8,405 declarations; export made with
  `lake env leanexport Folkman288.Main -- fe334_le_288`, 31.5 MB), allowing only the axioms
  `propext`, `Classical.choice` and `Quot.sound`: no errors, 28 minutes (largest memory 1.2 GB). It
  printed the statement back exactly as above.

To repeat the nanoda check from the project folder:
`lake env leanexport Folkman288.Main -- fe334_le_288 > fe334.ndjson`, then
`nanoda_bin gen/nanoda_config.json` (`nanoda_bin` is in the `bin` folder of the toolchain; the export
path in the config is relative to the current folder).  For 272:
`lake env leanexport Folkman272.Main -- fe334_le_272 > fe272.ndjson` and
`nanoda_bin gen/nanoda_config_272.json`; for 271:
`lake env leanexport Folkman271.Main -- fe334_le_271 > fe271.ndjson` and
`nanoda_bin gen/nanoda_config_271.json`.

The 272 proof:

* `lake env leanchecker --fresh Folkman272` replays every declaration that the 272 proof depends on
  through the kernel, starting from an empty environment: passed in 28 minutes (largest memory 3.5 GB).
* nanoda 0.4.17 checked an export of `fe334_le_272` and everything it depends on (8,047 declarations;
  export made with `lake env leanexport Folkman272.Main -- fe334_le_272`, 36.3 MB), allowing only the
  axioms `propext`, `Classical.choice` and `Quot.sound`: no errors, 32 minutes (largest memory 1.2 GB).
  It printed the statement back exactly as above.
