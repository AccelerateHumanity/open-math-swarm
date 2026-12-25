import ast
from collections import Counter
bad=0
for l in open('s1.txt'):
    e=int(l.split()[0]); S=set(ast.literal_eval(l[l.index('['):l.index(']')+1]))
    U=[u for u in S if (-u)%e not in S]
    H=[h for h in range(e) if all((s+h)%e in S for s in S)]
    if {(U[0]+h)%e for h in H}!=set(U): bad+=1
print("U not coset of stabiliser:",bad)
