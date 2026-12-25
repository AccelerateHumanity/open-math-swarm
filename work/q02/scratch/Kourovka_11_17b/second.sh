cd "$(dirname "$0")"
for f in S6_2 S8_2 O8-_2 O8+_2 O10-_2 O10+_2 J1; do ./per g/$f 60; done > res2.txt 2>&1
python3 orders.py > orders.txt 2>&1
