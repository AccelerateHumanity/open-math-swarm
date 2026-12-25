while pgrep -x crit >/dev/null; do sleep 5; done
cat c5.txt c7.txt c8.txt c9.txt c10.txt > all10.txt
awk 'NF==5{print $1,$2,$3,$4}' all10.txt | sort | uniq -c
time python3 /home/user/open-math-swarm/cloud/run.py 1500 ./prod all10.txt all10.txt 200000 > prod10.log
tail -3 prod10.log; grep -c FAIL prod10.log
