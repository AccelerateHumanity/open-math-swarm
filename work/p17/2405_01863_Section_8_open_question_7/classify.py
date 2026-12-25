# exceptional patterns: neither type I nor type II (see below)
import sys
def typ(pat):
    L=len(pat); r=(L-1)//2; h=len(pat[0])
    al=lambda p,c: set(p)=={c}
    if all(al(pat[i],'b' if i%2 else 'R') for i in range(1,L)): return 'Ix'   # x free
    if all(al(pat[i],'R' if i%2 else 'b') for i in range(0,L-1)): return 'Iy'
    dom=[('Rb'*h)[:h],('bR'*h)[:h]]
    for d in dom:
        if all(q==d for q in pat): return 'II'
        # x,y free
    for d in dom:
        if all(q==d for q in pat[1:-1]): return 'II-ends-free'
    return 'EXC'
from collections import Counter,defaultdict
c=Counter(); ex=[]
for l in open(sys.argv[1]):
    if l[0].isdigit():
        pat=l.split()[1:]; t=typ(pat); c[t]+=1
        if t in('EXC','II-ends-free'): ex.append((t,' '.join(pat)))
print(dict(c))
for e in ex[:int(sys.argv[2])]: print(*e)
