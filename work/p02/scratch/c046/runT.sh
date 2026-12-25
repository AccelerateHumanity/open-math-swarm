#!/bin/bash
cd /home/user/open-math-swarm/work/p02/scratch/c046
for n in 11 12 13 14 15 16 17 18 19 20 21 22; do nauty-gentreeg -q $n | ./tdom > tn_$n.txt; python3 rr.py tn_$n.txt | tail -3; done
