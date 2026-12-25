cd /home/user/open-math-swarm/work/p06/scratch/c005
for t in $(seq 1 20); do python3 /home/user/open-math-swarm/cloud/run.py 1500 bash entrun.sh > outent.txt 2>&1; grep -q "no free compute slot" outent.txt || break; done
