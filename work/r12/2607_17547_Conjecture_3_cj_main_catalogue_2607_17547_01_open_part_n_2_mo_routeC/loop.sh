#!/bin/bash
# loop.sh out secs cmd... : retry until a slot is free
o=$1; shift
for i in $(seq 30); do python3 /home/user/open-math-swarm/cloud/run.py "$@" > $o 2>&1; grep -q "no free compute" $o || break; done
