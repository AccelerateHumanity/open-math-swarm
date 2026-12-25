for n in 11 12 13; do nauty-geng -c -D4 -q $n | ./satharm 2>&1 | tail -4; done
