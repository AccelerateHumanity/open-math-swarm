cd /home/user/open-math-swarm/work/p04/scratch/c057
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
timeout 330 python3 schur_test.py 40 1 > /root/lab/tmp/c057_schur.txt 2>&1
timeout 300 python3 zd.py 700 > /root/lab/tmp/c057_zd.txt 2>&1
timeout 1100 python3 ind.py 60 > /root/lab/tmp/c057_ind.txt 2>&1
