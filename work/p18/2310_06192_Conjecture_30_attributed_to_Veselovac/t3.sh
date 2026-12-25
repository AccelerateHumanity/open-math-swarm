(timeout 200 python3 bp.py 4 4 11 > /root/lab/tmp/h4.txt 2>&1) & 
timeout 200 python3 bp.py 5 7 22 3 > /root/lab/tmp/h5.txt 2>&1
wait
