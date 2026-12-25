B=${1:-/root/lab/tmp/recount_p}
for n in 3 4 5 6; do for t in $(seq 2 $((n-1))); do for m in $(seq 2 $((n-1))); do timeout 500 $B $n $t $m || echo "TIMEOUT $n $t $m"; done; done; done
for t in 6 5; do timeout 900 $B 7 $t 2 || echo TIMEOUT 7 $t; done
