# one slot at a time through the shared runner; retry only when it reports no free slot
cd /home/user/open-math-swarm/work/q10/scratch/verify
go(){ out=$1; shift; for t in 1 2 3 4 5 6; do python3 /home/user/open-math-swarm/cloud/run.py "$@" > $out 2>&1; grep -q "no free compute slot" $out || return; done; }
go lt_cover.txt 900 python3 latin_check.py cover
go lt_ex.txt 1750 python3 latin_check.py ex 0 1
go lt_graphs.txt 900 python3 latin_check.py graphs
go lt_rand.txt 900 python3 latin_check.py rand 1
echo FINISHED > lt_done.txt
