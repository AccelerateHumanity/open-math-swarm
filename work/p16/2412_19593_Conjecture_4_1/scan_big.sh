#!/bin/sh
# larger ranks with the compiled scan program (first argument)
for x in "A 9" "B 8" "C 8" "D 8" "B 9" "C 9" "D 9" "E 8"; do $1 $x; done
