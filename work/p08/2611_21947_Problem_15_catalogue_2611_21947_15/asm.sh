D=$(dirname $0); python3 $D/gen1.py $D
(cat $D/part1.txt $D/part2.txt; [ -f $D/part3.txt ] && cat $D/part3.txt; echo; echo 'end Swarm') > $D/full.lean
