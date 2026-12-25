for x in 16 8x2 4x4 4x2x2 2^4 D8 SD16 M16 Q16 D4x2 Q8x2 4s4 22s4 Pauli; do ./sa "g/$x" 1 60 5 0.2 0.01 2500 > "D_$x.log"; done
for x in 222 42 D4 Q8 8; do ./sa "g/$x" 2 170 5 0.2 0.01 15000 > "D2_$x.log"; done
