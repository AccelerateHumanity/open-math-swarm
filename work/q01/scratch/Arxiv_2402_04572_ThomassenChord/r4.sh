cd "$(dirname "$0")"
seq 2 17 | xargs -P 4 -I{} sh -c "D={} NX=8 python3 cegar2.py 35 1 420 1" | grep --line-buffered -E "UNSAT|FOUND|TIMEOUT"
