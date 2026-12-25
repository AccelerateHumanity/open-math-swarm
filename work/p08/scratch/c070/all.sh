python3 token.py; python3 homom.py | sort | uniq -c | grep -c ok
python3 homom.py | grep FAIL
for a in "3 2 6 1" "3 2 12 12" "3 3 9 12" "4 2 8 2" "4 2 16 15" "4 3 12 15" "3 4 12 15" "2 3 12 5"; do ./hyp $a 1; done
