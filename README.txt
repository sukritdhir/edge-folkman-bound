Supplement to the paper

    S. Dhir, The edge Folkman number F_e(3,3;4) is at most 271   (version 2, December 2026)

Version 1 of the paper (November 2026, doi:10.5281/zenodo.24491467) proved the bound 483; its supplement is not
repeated here, except for the folder lean/.


1. WHAT IS PROVED BY THESE FILES

Every certificate file describes a graph G (a list of vertices and edges), a number d_e for every edge and a weight
w_T for every triangle.  A checker verifies
   (1) G contains no K4 (exhaustive search), and the listed triples are triangles of G,
   (2) sum_e d_e <= 3 sum_T w_T                                    (exact integers),
   (3) the matrix A with A_ee = 2 d_e and A_ef = 3 w_T for two edges e, f of T is positive definite
       (exact integers: an approximate Cholesky factor and an exact residual, Lemma 16 of the paper).
By Lemma 3 of the paper, (2) and (3) show that every coloring of the edges of G with two colors contains a
monochromatic triangle.  With (1) this proves  F_e(3,3;4) <= number of vertices of G.

The main result is the file gr288/gr271_cert.txt.gz (271 vertices).


2. QUICK CHECK OF THE MAIN RESULT

    python3 check2.py gr288/gr271_cert.txt.gz --shift 1361

About one minute on four cores, less than 2 GB of memory.  The last line of the output must be

    CHECK2 PASSED: the graph has 271 vertices, contains no K4 and arrows (3,3); hence F_e(3,3;4) <= 271.

check2.py reads the graph as a list of edges and knows nothing about its algebraic definition.  The first program
does the same check and also builds the graph from its definition over the Galois ring:

    python3 gr288/verify_gr.py gr288/gr271_cert.txt.gz --shift 1361

(The option --shift only saves time.  Without it both programs choose a shift from a floating-point estimate.)


3. REQUIREMENTS

Python 3 with numpy and scipy; check2.py also needs python-flint.  g288_facts.py needs only Python.
The logs in this supplement were produced with Python 3.13.18, numpy 2.5.3, scipy 1.18.1 and python-flint 0.9.0
(FLINT 3.6.0) on a Linux machine with four cores and 15 GB of memory.

    pip install numpy scipy python-flint

Memory. Largest resident memory of a single run, sampled every two seconds while the logs of this supplement were
produced: 2.0 GB (spectrum_g288.py); the next largest was 1.9 GB (verify_gr.py on gr288_cert.txt.gz).


4. FILES

  README.txt             this file
  SHA256SUMS             SHA-256 checksums of all other files (check with: sha256sum -c SHA256SUMS)
  run_all.sh             repeats all computations for Theorems 1 and 2 (Sections 3 to 6); see section 6 below
  check2.py              the second verification program (Section 6.2), written for version 2 of the paper
  make_tests.py          modified certificates that the programs must reject (Section 6.3)
  beta0.py               the test with equal weights for G272 and G271 (Section 5; floating point, no proof)
  make_tables.py         extracts the numbers of Table 3 from the folder logs/

  gr288/                 THE MAIN RESULT (Theorems 1 and 2)
    gr288_cert.txt.gz      certificate for G288 (288 vertices; w_T = 1, d_e = 13.9)
    gr272_cert.txt.gz      certificate for G272 = G288 minus a K_{8,8}
    gr271_cert.txt.gz      certificate for G271 = G272 minus one vertex
    verify_gr.py           the first verification program (builds the graph over the ring GR(4,3))
    g288_facts.py          checks the statements of Sections 3.2 and 3.3 and Proposition 14 by direct computation,
                           and that the three files contain the graphs of Theorem 2
    spectrum_g288.py       Proposition 13: the minimal polynomial of the matrix M of G288,
                           lambda_min(M) = -6 - 4 cos(2 pi/9)

  lean/                  Lemma 3 in Lean 4 with Mathlib, unchanged from version 1 (not re-run for version 2).
                         Its own README.txt names verify_q2.py and check_independent.py, the programs of the
                         supplement of version 1; the programs of this paper are the ones listed here.

  logs/                  the output of one complete run of run_all.sh (one file per run; the first line is the
                         command, the last line the running time), with the summary run_all.out
  tests/                 results.txt and the outputs of the two programs on the seven modified certificates
                         (the modified files themselves are written again by make_tests.py)


5. THE FORMAT OF THE CERTIFICATE FILES

Text files, compressed with gzip; the programs read the compressed files.  Lines:

    # ...                comment
    ring 4 3 1 2 1       the ring: modulus 4 and the coefficients 3, 1, 2, 1 of the polynomial x^3 + 2x^2 + x + 3,
                         constant term first (read by verify_gr.py and g288_facts.py)
    scale S              all numbers D and W below are integers; d_e = D/S and w_T = W/S
    v n a0 a1 a2 b0 b1 b2
                         vertex number n is the class of the vector (a0 + a1 x + a2 x^2, b0 + b1 x + b2 x^2)
    e i j D              edge {i,j} with d_e = D/S
    t i j k W            triangle {i,j,k} with w_T = W/S; the three files list every triangle of their graph

check2.py uses only the lines scale, v (the number), e and t.


6. THE RUN AND ITS LOGS

    ./run_all.sh         Theorems 1 and 2

The script prints one line per run and writes the complete output to logs/NAME.log.  The logs in this supplement
come from one run of the script in a fresh copy of this folder.  Running times in seconds on the machine described
above, with the last line of each log, are listed in logs/run_all.out.
  run_all.sh: 11 runs, 1216 seconds in all (20 minutes); the longest runs were spectrum_g288 (913 s), make_tests
    (61 s), check2_288 (54 s).

    python3 make_tables.py logs

prints the numbers of Table 3 of the paper as they follow from the logs.  All bounds are recomputed from the
integers in the logs and rounded down.


7. WHAT EACH RUN SHOWS

  g288_facts           the ring, the group K (sum-free), the graph G288 (288 vertices, degree 64, 14 triangles on
                       every edge, no K4), fibers and parts, the sets U and W, Proposition 14; the three
                       certificate files contain G288, G288 - (U u W) and G288 - (U u W u {z})
  verify_gr_288/272/271   first program: steps (1) to (4) of Section 6.1 for the three files
  check2_288/272/271      second program: steps (1) to (3)
  spectrum_g288        Proposition 13: p(M) = 0 modulo seven primes whose product exceeds twice the largest
                       possible entry; p is squarefree with 31 real roots, and no proper divisor of p
                       annihilates M
  make_tests           both programs accept the third modified file and reject the other six; K6 and K5
  beta0_272, beta0_271 with equal weights the quotient sum d / (3 sum w) is at least 1.0049 and 1.0066
                       (floating point)


8. NOTES

* A statement is proved in the paper only if it is called proved there.  Values of the ratio beta, the results of
  beta0.py and all statements about searches are floating-point results.
* All programs were written by the AI system named in the paper's statement on the use of AI.  "Second program"
  means: written separately, after the results had been found, sharing no code with the first program.
* The folder lean/ is taken over from version 1 and keeps its original text, including its British spelling.
