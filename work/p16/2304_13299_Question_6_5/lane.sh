#!/bin/bash
# lane L runs chunks r = L, L+3, ... of 30
cd "$(dirname "$0")"
for ((r=$1; r<30; r+=3)); do
  python3 /home/user/open-math-swarm/cloud/run.py 1800 bash -c "nauty-geng -cq 11 $r/30 | ./filt > n11/part_$r.tmp && mv n11/part_$r.tmp n11/part_$r.g6"
done
