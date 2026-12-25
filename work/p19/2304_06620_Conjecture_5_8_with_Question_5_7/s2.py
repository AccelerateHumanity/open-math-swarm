# single-set: which statements hold for asymmetric S, u in S with -u notin S
import ast
bad=0;ex=[0]*5
for l in open('s1.txt'):
    e=int(l.split()[0]); S=set(ast.literal_eval(l[l.index('['):l.index(']')+1]))
    U=[u for u in S if (-u)%e not in S]
    good=[u for u in U if all((u-y)%e in S for y in S)]
    if len(good)<len(U): bad+=1; print(e,sorted(S),"U",U,"good",good) if bad<25 else 0
    if not good: print("NONE",e,S)
print(bad)
