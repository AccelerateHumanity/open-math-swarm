while read a b; do n=$(( (a-1)*(2*b-1)/2 - 1 )); timeout 60 python3 refl.py $a $b $n || echo timeout $a $b; done <<X
11 3
12 3
13 3
14 3
8 4
9 4
10 4
11 4
7 5
8 5
9 5
7 6
8 6
4 9
4 12
4 14
5 10
6 8
X
