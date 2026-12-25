#!/bin/bash
# retry until a compute slot is free
cd /home/user/open-math-swarm/work/q05/scratch/Kourovka_14_44
for t in $(seq 1 30); do
  python3 /home/user/open-math-swarm/cloud/run.py 1750 gap -q -c "lo:=$1;hi:=$2;" gen2.g </dev/null > $3.jsonl 2>$3.err
  if ! grep -q 'no free compute slot' $3.err; then echo done >> $3.err; break; fi
done
