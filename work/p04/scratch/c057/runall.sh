cd /home/user/open-math-swarm/work/p04/scratch/c057
R="python3 /home/user/open-math-swarm/cloud/run.py"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
$R 1700 python3 ind.py 80 > /root/lab/tmp/c057_ind.txt 2>&1 &
wait
