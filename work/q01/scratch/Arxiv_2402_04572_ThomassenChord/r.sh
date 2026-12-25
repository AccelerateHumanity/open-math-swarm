for j in "35 1 8" "35 1 7" "35 1 9" "31 1 7" "27 1 6" "23 1 5" "35 0 16" "29 0 14"; do ( for s in 1 2; do ./st $j $s 200 0.15; done ) & done; wait
