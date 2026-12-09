# The edge Folkman number F_e(3,3;4) is at most 271

This repository contains the paper

> Sukrit Dhir, *The edge Folkman number F_e(3,3;4) is at most 271*, version 2, December 2026

together with the certificate files, two programs that verify them, the output of these programs, and a formal
proof of the main lemma for the proof assistant Lean 4.

The paper and its supplement are archived at Zenodo: https://doi.org/10.5281/zenodo.24985150. The folder
`version2/` holds the same files, unpacked. The paper is a preprint and has not been peer reviewed.

The edge Folkman number F_e(3,3;4) is the smallest number of vertices of a graph that contains no K_4 and has a
monochromatic triangle in every coloring of its edges with two colors. The best known lower bound is 21 (Bikov and
Nenov, 2020), and the best upper bound in the literature is 786 (Lange, Radziszowski and Xu, 2014). Version 1 of
the paper proved 483. Version 2 uses the same method, a criterion with a separate weight for each triangle, with a
new graph on 288 vertices defined over the Galois ring GR(4,3). Deleting 17 of its vertices leaves a graph on 271
vertices that satisfies the criterion, so F_e(3,3;4) <= 271.

## Check the result yourself

The quickest check needs Python 3 with NumPy, SciPy and python-flint, and takes about a minute:

```
cd version2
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

`bash run_all.sh` in `version2/` repeats all computations of the paper (about 20 minutes on four cores; allow 3 GB
of free memory). The folders `version2/logs/` and `version2/tests/` contain the output of exactly this script.

## What is where

| Path | Content |
|---|---|
| `version2/folkman271.pdf` | the paper (version 2) |
| `version2/README.txt` | the full list of files of version 2, the requirements and the format of the certificates |
| `version2/gr288/` | the certificates for 288, 272 and 271 vertices, the first verification program, and the programs that check the graph and its spectrum |
| `version2/check2.py` | the second verification program |
| `version2/logs/`, `version2/tests/` | the output of both programs, also on modified certificates that they must reject |
| `version2/lean/` | Lemma 3 for Lean 4 with Mathlib, unchanged from version 1 |
| all other files | version 1 (see below) |

## Version 1

Version 1 (November 2026, https://doi.org/10.5281/zenodo.24491467) proved F_e(3,3;4) <= 483 with an induced
subgraph of the graph Q(277,6). It also showed that the graph Q(97,6), on 588 vertices, passes the eigenvalue test
of Dudek and Rödl. Its files are the ones outside `version2/`, unchanged: the paper `folkman-upper-bound.pdf`, the
list of files `README.txt`, the certificates in `certificates/`, the verification programs `verify_q2.py` and
`check_independent.py`, the programs and logs of the search in `search/`, and earlier certificates in `g941/`.
The quickest check of 483 needs Python 3 with NumPy:

```
python3 verify_q2.py certificates/folkman_upper_483_q277s.txt
```

## Use of AI

The results were found by the AI system Claude (Anthropic) in research sessions that the author set up and
directed. See the statement at the end of the paper.

## License

The papers and the files of this repository are made available under the Creative Commons Attribution 4.0
International license (CC BY 4.0).
