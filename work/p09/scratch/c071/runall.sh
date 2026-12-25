for x in "7 3" "8 3" "6 4" "4 6" "4 7" "5 5" "9 3" "5 6" "7 4"  "10 3" "6 5"; do timeout 200 python3 refl.py $x || echo timeout $x; done
