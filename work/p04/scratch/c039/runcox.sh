X=/tmp/claude-0/-home-user-open-math-swarm/bdd9b257-ed28-5dd3-bc95-caac4e0a1562/scratchpad/cox
for a in "A 3" "B 2" "B 3" "H 3" "A 4" "D 4" "B 4" "D 5"; do $X $a br; done
$X F 4 br 20000; $X A 6 br 2000; $X D 6 br 1000
for a in "I 2 pbr 5" "I 2 pbr 8" "B 3 pbr" "H 3 pbr" "D 4 pbr" "B 4 pbr" "F 4 pbr 100000"  "B 5 pbr 50000" "H 4 pbr 2000"; do set -- $a; timeout 200 $X $a; done
