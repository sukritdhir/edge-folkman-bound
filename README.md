# The edge Folkman number F_e(3,3;4) is at most 271

This repository contains the paper

> Sukrit Dhir, *The edge Folkman number F_e(3,3;4) is at most 271*, version 3, December 2026

together with its supplement: the certificate files, two programs that verify them, the output of these programs,
and formal proofs of the bounds 271, 272 and 288 for the proof assistant Lean 4.

The paper and its supplement are archived at Zenodo: https://doi.org/10.5281/zenodo.25112192. The files of the
supplement are at the top level of this repository, unpacked and unchanged. The paper is a preprint and has not
been peer reviewed.

The edge Folkman number F_e(3,3;4) is the smallest number of vertices of a graph that contains no K_4 and has a
monochromatic triangle in every coloring of its edges with two colors. The best known lower bound is 21 (Bikov and
Nenov, 2020), and the best upper bound in the refereed literature is 786 (Lange, Radziszowski and Xu, 2014).
Version 1 of the paper proved 483. Versions 2 and 3 use the same method, a criterion with a separate weight for
each triangle, with a new graph on 288 vertices defined over the Galois ring GR(4,3). Deleting 17 of its vertices
leaves a graph on 271 vertices that satisfies the criterion, so F_e(3,3;4) <= 271. Two separately written programs
verify the certificate in exact integer arithmetic, and the bound has also been formally verified in Lean 4, with
every computation checked by the kernel of Lean.

## Check the result yourself

### The formal proof in Lean 4

The folder `lean271/` is a Lean 4 project that proves, with Mathlib, that there is a graph on 271 vertices that
contains no K_4 and in which every coloring of the edges with two colors has a monochromatic triangle:

```lean
theorem fe334_le_271 : ∃ G : SimpleGraph (Fin 271), G.CliqueFree 4 ∧
    ∀ c : Sym2 (Fin 271) → Bool, ∃ a b d : Fin 271, G.Adj a b ∧ G.Adj a d ∧ G.Adj b d ∧
      c s(a, b) = c s(a, d) ∧ c s(a, b) = c s(b, d)
```

The theorems `fe334_le_272` and `fe334_le_288` state the same for 272 and 288 vertices. Every computation in the
three proofs is carried out by the kernel of Lean. There is no `native_decide` and no `sorry`, and the build fails
if a theorem depends on an axiom other than the three standard ones (`propext`, `Classical.choice` and
`Quot.sound`). To check the proofs, install Lean with elan (https://lean-lang.org) and run

```
cd lean271
lake exe cache get
lake build
```

`lake exe cache get` downloads the compiled Mathlib (version 4.36.0, the version the project asks for). After that,
checking the three proofs takes about 25 minutes on a computer with four cores and 16 GB of memory.
`lean271/README.md` explains how the proofs work.

### The certificate in Python (about a minute)

The quickest check needs Python 3 with NumPy, SciPy and python-flint (`pip install numpy scipy python-flint`):

```
python3 check2.py gr288/gr271_cert.txt.gz --shift 1361
```

The program checks that the graph contains no K_4 and verifies the certificate in exact integer arithmetic. The
last line of its output begins with

```
CHECK2 PASSED: the graph has 271 vertices, contains no K4 and arrows (3,3); hence F_e(3,3;4) <= 271.
```

The first verification program does the same check and also builds the graph from its definition over the ring:

```
python3 gr288/verify_gr.py gr288/gr271_cert.txt.gz --shift 1361
```

`bash run_all.sh` repeats all Python computations of the paper (about 20 minutes on four cores; allow 3 GB of free
memory). The folders `logs/` and `tests/` contain the output of exactly this script.

## What is where

| Path | Content |
|---|---|
| `folkman271_v3.pdf` | the paper (version 3) |
| `lean271/` | the formal proofs of the bounds 271, 272 and 288 in Lean 4, with their own `README.md` and `SHA256SUMS` |
| `gr288/` | the certificates for 288, 272 and 271 vertices, the first verification program, and the programs that check the graph and its spectrum |
| `check2.py` | the second verification program |
| `run_all.sh`, `logs/`, `tests/` | the script that repeats all computations, and the output of both programs, also on modified certificates that they must reject |
| `beta0.py`, `make_tests.py`, `make_tables.py` | the test with equal weights, the modified certificates, and the numbers of Table 3 |
| `lean/` | Lemma 3 for Lean 4 with Mathlib, unchanged from version 1 |
| `README.txt`, `SHA256SUMS` | the list of files, the requirements, the format of the certificates, and the checksums (`sha256sum -c SHA256SUMS`); both were written for version 2 and do not cover `lean271/` |
| `version2/` | the paper of version 2 |
| `version1/` | version 1 (the bound 483) with all its files |

## Earlier versions

**Version 2** (December 2026, https://doi.org/10.5281/zenodo.24985150) has the same theorems, proofs and
certificates. Its supplement consists of the files at the top level of this repository without the folder
`lean271/`, which is new in version 3. The folder `version2/` holds the paper of version 2.

**Version 1** (November 2026, https://doi.org/10.5281/zenodo.24491467) proved F_e(3,3;4) <= 483 with an induced
subgraph of the graph Q(277,6). It also showed that the graph Q(97,6), on 588 vertices, passes the eigenvalue test
of Dudek and Rödl. All its files are in the folder `version1/`, unchanged. The quickest check of 483 needs Python 3
with NumPy:

```
cd version1
python3 verify_q2.py certificates/folkman_upper_483_q277s.txt
```

## Use of AI

The results were found by the AI system Claude (Anthropic) in research sessions that the author set up and
directed. See the statement at the end of the paper.

## License

The papers and the files of this repository are made available under the Creative Commons Attribution 4.0
International license (CC BY 4.0).
