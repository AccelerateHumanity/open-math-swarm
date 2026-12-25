cd /home/user/open-math-swarm/work/q05/scratch/Kourovka_21_2
until grep -q done alt_out.txt; do python3 ../../../../cloud/run.py 1800 python3 alt.py 131 1100 > alt_out.txt 2>&1; sleep 5; done
