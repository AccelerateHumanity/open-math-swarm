for k in 20 21 22 23; do timeout 100 ./s 120 $k 6 0 0 20000000 3 11 | head -1; done
for g in 30 40; do for k in 21 22 23; do timeout 100 ./s 120 $k 6 1 $g 20000000 2 13 | head -1; done; done
for e in 6 7 8; do for k in 21 22; do timeout 100 ./s 120 $k 6 2 $e 20000000 2 17 | head -1; done; done
for g in 20 24; do for k in 15 16; do timeout 100 ./s 60 $k 6 1 $g 20000000 3 19 | head -1; done; done
for e in 3 4; do for k in 13 14 15 16; do timeout 60 ./s 60 $k 6 2 $e 20000000 2 23 | head -1; done; done
