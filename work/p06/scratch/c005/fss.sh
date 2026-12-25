cd /home/user/open-math-swarm/work/p06/scratch/c005
for a in 0.2 0.3; do for N in 1000 2000 4000 8000 16000 32000; do r=$((640000/N)); [ $r -lt 6 ] && r=6; echo "N=$N reps=$r"; ./fe2 $N $r $a; done; done
