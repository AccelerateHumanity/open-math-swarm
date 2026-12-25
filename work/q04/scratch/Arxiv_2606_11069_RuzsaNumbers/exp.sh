for m in 60 80; do
 for k in 13 14 15 16 17 18 19 20 21; do timeout 60 ./s $m $k 6 0 0 3000000 4 7 | head -1; done
 for e in 1 2 3 4 5 6; do for k in 15 16 17 18; do timeout 60 ./s $m $k 6 2 $e 3000000 3 3 | head -1; done; done
 for g in 10 14 18 22 26; do for k in 15 16 17 18; do timeout 60 ./s $m $k 6 1 $g 3000000 3 5 | head -1; done; done
done
