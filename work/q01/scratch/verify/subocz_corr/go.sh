cd "$(dirname "$0")"
for c in "$@"; do a=${c%-*}; b=${c#*-}
 until python3 /home/user/open-math-swarm/cloud/run.py 1800 python3 d.py $a $b 1 > o_$a.txt 2>e_$a.txt; do grep -q "no free" o_$a.txt e_$a.txt || { echo "FAIL $c"; break; }; done
done; echo done
