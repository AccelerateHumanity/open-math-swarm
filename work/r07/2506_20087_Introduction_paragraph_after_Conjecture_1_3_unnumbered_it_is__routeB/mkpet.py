# Petersen inflations: doubled perfect matching; vertices in I replaced by K_{3,4}
import itertools,sys
def g6(n,E):
    E={(min(e),max(e)) for e in E};b=[1 if (i,j) in E else 0 for j in range(1,n) for i in range(j)]
    while len(b)%6:b.append(0)
    return chr(63+n)+''.join(chr(63+int(''.join(map(str,b[i:i+6])),2)) for i in range(0,len(b),6))
P=[(i,(i+1)%5) for i in range(5)]+[(5+i,5+(i+2)%5) for i in range(5)]+[(i,i+5) for i in range(5)]
def build(I,dbl):
    n=0;ports={};E=[]
    for v in range(10):
        if v in I:
            o=list(range(n,n+4));i=list(range(n+4,n+7));n+=7;E+=[(a,b) for a in o for b in i];ports[v]=list(o)
        else: ports[v]=[n]*4;n+=1
    for (u,v) in P:
        for _ in range(2 if (u,v) in dbl else 1): E.append((ports[u].pop(),ports[v].pop()))
    return g6(n,E)
seen=set()
for s in itertools.product([0,1],repeat=5):
    I={i+5*s[i] for i in range(5)};print(build(I,{(i,i+5) for i in range(5)}))
