#!/bin/bash
cd /home/user/open-math-swarm/work/q06/scratch/OEIS_253187
for p in "5 10" "5 7" "5 9" "5 13" "6 5" "6 7" "7 5"; do ./check $p 1000000000; done
