for n in $(seq $1 $2); do nauty-gentreeg -p -q $n | ./trees $n; done
