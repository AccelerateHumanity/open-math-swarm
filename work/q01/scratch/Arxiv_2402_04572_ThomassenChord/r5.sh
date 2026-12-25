cd "$(dirname "$0")"
printf '%s\n' "16 33 1" "15 33 1" "14 33 1" "13 33 1" "12 33 1" "11 33 1"  "10 33 1" "9 33 1" "8 33 1" "7 33 1" "6 33 1" "5 33 1" "4 33 1" "3 33 1" "2 33 1" "0 33 1" | xargs -P 3 -L1 sh -c 'D=$0 python3 cegar2.py $1 $2 400 1' | grep --line-buffered -E "UNSAT|FOUND|TIMEOUT"
