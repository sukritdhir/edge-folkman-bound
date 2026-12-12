# Version 1: F_e(3,3;4) <= 483

This folder holds version 1 of the paper, *The edge Folkman number F_e(3,3;4) is at most 483* (November 2026,
`folkman-upper-bound.pdf`), and all files of its supplement, unchanged. Both are archived at Zenodo:
https://doi.org/10.5281/zenodo.24491467.

Version 1 proved F_e(3,3;4) <= 483 with an induced subgraph of the graph Q(277,6). It also showed that the graph
Q(97,6), on 588 vertices, passes the eigenvalue test of Dudek and Rödl. Versions 2 and 3, at the top level of this
repository, improve the bound to 271 with the same method.

`README.txt` lists the files. The quickest check needs Python 3 with NumPy:

```
python3 verify_q2.py certificates/folkman_upper_483_q277s.txt
```
