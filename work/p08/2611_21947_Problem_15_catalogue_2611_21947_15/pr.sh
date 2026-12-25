D=$(dirname $0); bash $D/asm.sh; python3 /home/user/open-math-swarm/cloud/leancheck.py --probe $D/full.lean > /root/lab/tmp/p15.out 2>&1
sed -i 's#/home/user/open-math-swarm/work/p08/2611_21947_Problem_15_catalogue_2611_21947_15/##' /root/lab/tmp/p15.out
grep -n -A7 "error\|MEMORY\|exit" /root/lab/tmp/p15.out | cut -c1-300 | head -${1:-100}; grep -A1 "⊢" /root/lab/tmp/p15.out | cut -c1-700|head -60
