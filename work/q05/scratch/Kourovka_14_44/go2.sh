#!/bin/bash
cd /home/user/open-math-swarm/work/q05/scratch/Kourovka_14_44
for t in $(seq 1 20); do
  python3 /home/user/open-math-swarm/cloud/run.py 1700 python3 opt4.py 10 s2.jsonl > o2.txt 2>&1
  if ! grep -q 'no free compute slot' o2.txt; then break; fi
done
