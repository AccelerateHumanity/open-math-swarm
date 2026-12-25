#!/bin/bash
# driver.sh n parts workers maxsec : runs all parts of order n that have no DONE line yet, each within the 30 min limit
n=$1; P=$2; W=$3; M=$4
one(){ f=data/r$1.$2.$3.txt; for t in 1 2 3 4 5 6 7 8; do grep -q '^DONE' $f 2>/dev/null && return; python3 /home/user/open-math-swarm/cloud/run.py 1790 ./solve $1 data/s$1.bin data/lib.txt $2 $3 $f minb 9 maxsec $4 >> data/driver.log 2>&1; done; }
export -f one
seq 0 $((P-1)) | xargs -P $W -I{} bash -c "one $n {} $P $M"
echo "ALL $n finished" >> data/driver.log
