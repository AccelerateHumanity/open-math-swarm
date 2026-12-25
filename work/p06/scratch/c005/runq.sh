cd /home/user/open-math-swarm/work/p06/scratch/c005
for q in $@; do for i in 1 3 5 0 2 4; do echo "== q=$q inf=$i"; timeout 240 python3 rdq_sat.py $q $i; done; done
