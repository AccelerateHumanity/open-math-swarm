A=/home/user/open-math-swarm/work/q04/scratch/Paper_AcyclicEdgeColoringConjecture/aec
r(){ echo "$*"; }
r all n=10; nauty-geng -q 10 | $A
for a in "11 4" "12 4" "13 4" "12 3" "14 3" "16 3" "11 6" "12 5" "12 6" "14 4"; do set -- $a; r regular $a; nauty-geng -cq -d$2 -D$2 $1 | $A; done
for a in "11 2" "12 1" "12 2" "12 3" "12 4" "13 2" "13 4" "14 3" "14 2" "14 1" "15 2" "16 3"; do set -- $a; r complement of regular $a; nauty-geng -q -d$2 -D$2 $1 | $A -c; done
