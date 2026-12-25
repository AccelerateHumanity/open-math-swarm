#!/bin/bash
cd /home/user/open-math-swarm/work/p02/scratch/c046
nauty-geng -cq 10 | ./dom > newton_10.txt
python3 rr.py newton_10.txt | tail -5
