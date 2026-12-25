for g in 222 Q8 D4 42 8; do ./exh g/$g; done > exh.log
python3 check.py > check.out
