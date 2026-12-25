python3 cocrit.py 3 4 9 11 7 25 1 | tail -1
python3 cocrit.py 3 4 9 11 6 25 1| tail -1
python3 cocrit.py 3 5 14 15 12 60 1| tail -1
for n in 15 16 17 18; do python3 cocrit.py 3 5 14 $n 11 100 1| tail -2; done
