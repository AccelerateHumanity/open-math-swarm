a=$1;b=$2;s=$3
/root/lab/tmp/annAll $a $b $s 700 0.9 0.25 250 > smp/$a.$b.$s.txt 2>/dev/null
timeout 1500 python3 cover.py smp/$a.$b.$s.txt > smp/$a.$b.$s.out 2>&1
