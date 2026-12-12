#!/bin/bash
# run_all.sh -- repeats the computations for Theorems 1 and 2 of the paper
# "The edge Folkman number F_e(3,3;4) is at most 271" (Sections 3 to 6).
# Every run writes its output to logs/NAME.log; this script prints the last line of each.
# Needs Python 3 with numpy, scipy and python-flint.  About 30 minutes on four cores and 3 GB of memory.
cd "$(dirname "$0")"
mkdir -p logs
fail=0
run() {  # name command...
  name=$1; shift; t0=$SECONDS
  { echo "\$ $*"; "$@"; } > logs/$name.log 2>&1
  rc=$?
  last=$(tail -n 1 logs/$name.log | cut -c1-200)
  echo "[$((SECONDS - t0)) s]" >> logs/$name.log
  echo "$name [$((SECONDS - t0)) s]: $last"
  if [ $rc -ne 0 ]; then echo "   FAILED: $name (exit code $rc)"; fail=1; fi
}
C="gr288/gr288_cert.txt.gz gr288/gr272_cert.txt.gz gr288/gr271_cert.txt.gz"

# the graph G288 and the graphs of Theorem 2 (Sections 3.2, 3.3; Proposition 14)
run g288_facts        python3 gr288/g288_facts.py $C
# the first program (Section 6.2)
run verify_gr_288     python3 gr288/verify_gr.py gr288/gr288_cert.txt.gz --shift 30
run verify_gr_272     python3 gr288/verify_gr.py gr288/gr272_cert.txt.gz --shift 3638
run verify_gr_271     python3 gr288/verify_gr.py gr288/gr271_cert.txt.gz --shift 1361
# the second program (Section 6.2)
run check2_288        python3 check2.py gr288/gr288_cert.txt.gz --shift 30
run check2_272        python3 check2.py gr288/gr272_cert.txt.gz --shift 3638
run check2_271        python3 check2.py gr288/gr271_cert.txt.gz --shift 1361
# the minimal polynomial of the matrix M of G288 (Proposition 13)
run spectrum_g288     python3 gr288/spectrum_g288.py
# modified certificates (Section 6.3); the files and the single outputs go to tests/
run make_tests        python3 make_tests.py gr288/gr271_cert.txt.gz tests --run
# equal weights fail for G272 and G271 (Section 5; floating point, not part of a proof)
run beta0_272         python3 beta0.py gr288/gr272_cert.txt.gz
run beta0_271         python3 beta0.py gr288/gr271_cert.txt.gz

if [ $fail -eq 0 ]; then echo "run_all.sh: all runs ended normally"; else echo "run_all.sh: AT LEAST ONE RUN FAILED"; fi
exit $fail
