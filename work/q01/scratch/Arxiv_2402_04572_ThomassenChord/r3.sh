cd "$(dirname "$0")"
printf '%s\n' "9 0" "11 0" "13 0" "15 0" "17 0" "15 1" "19 1" "23 1" "27 1" "31 1" "35 1" "39 1" | xargs -P 3 -I{} sh -c "python3 cegar.py {} 300 1" | grep -E "UNSAT|FOUND|TIMEOUT"
