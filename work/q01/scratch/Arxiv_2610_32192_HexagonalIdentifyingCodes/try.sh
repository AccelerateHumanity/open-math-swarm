out=$1; shift
for i in $(seq 8); do python3 /home/user/open-math-swarm/cloud/run.py "$@" > $out.tmp 2>&1; grep -q "no free compute" $out.tmp || break; sleep 3; done; mv $out.tmp $out.log
