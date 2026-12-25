#!/bin/bash
cd /home/user/open-math-swarm/work/s10/2611_37797_Question_1_Section_4
python3 leafgen.py | /root/lab/tmp/domfilter > /root/lab/tmp/survleaf.txt
python3 analyze.py < /root/lab/tmp/survleaf.txt 2>&1 | grep -v stack > /root/lab/tmp/anleaf.txt
