cd /home/user/open-math-swarm/work/p06/scratch/c005
for N in 1000 2000 4000 8000 16000; do r=$((320000/N)); [ $r -lt 8 ] && r=8; echo "N=$N reps=$r"; ./fe2 $N $r 0.2; done
