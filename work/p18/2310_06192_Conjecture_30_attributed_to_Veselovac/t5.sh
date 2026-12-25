timeout 1700 python3 facts.py f5.jsonl 5 5 18 5 45 > /root/lab/tmp/h5.txt 2>&1 &
timeout 1700 python3 facts.py f6.jsonl 6 14 19 4 100 > /root/lab/tmp/h6.txt 2>&1 
wait
