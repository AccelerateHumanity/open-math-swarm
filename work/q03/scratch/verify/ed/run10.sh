for r in 0 1 2; do (nauty-geng -cq 10 $r/3 | ./enum > e10.$r) & done; wait
