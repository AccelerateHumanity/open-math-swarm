for n in 16 18; do echo n=$n; nauty-geng -q -d3 -D3 $n | python3 rigcheck.py; done
