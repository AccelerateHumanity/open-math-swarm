set -e
for f in nauty nautil naugraph schreier naurng; do gcc -O3 -march=native -DMAXN=64 -c /tmp/claude-0/-home-user-open-math-swarm/71076c88-05a0-5d9e-afd5-12571f059bc3/scratchpad/src/pynauty-2.8.8.1/src/nauty2_8_8/$f.c -I/tmp/claude-0/-home-user-open-math-swarm/71076c88-05a0-5d9e-afd5-12571f059bc3/scratchpad/src/pynauty-2.8.8.1/src/nauty2_8_8 -o data/$f.o; done
g++ -O3 -march=native -DMAXN=64 -I/tmp/claude-0/-home-user-open-math-swarm/71076c88-05a0-5d9e-afd5-12571f059bc3/scratchpad/src/pynauty-2.8.8.1/src/nauty2_8_8 solve.cpp data/*.o -lcadical -o solve
