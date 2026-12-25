A=/home/user/open-math-swarm/work/q04/scratch/Paper_AcyclicEdgeColoringConjecture/aec
case $1 in
a) for x in "-D1 11" "-D2 11" "-D3 11 14:16" "-D4 11 19:22" "-D5 11 23:27"; do echo "n=11 $x"; nauty-geng -q $x | $A; done;;
b) echo "n=11 -D6 27:33 part $2/4"; nauty-geng -q -D6 11 27:33 $2/4 | $A;;
c) for x in "-d3 11 17:24" "-d2 11 11:21" "-d1 11 6:18" "11 0:0"; do echo "n=11 complement $x"; nauty-geng -q $x | $A -c; done;;
esac
