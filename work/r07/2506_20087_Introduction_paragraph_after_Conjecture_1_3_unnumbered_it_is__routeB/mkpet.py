# Petersen inflations: inflated set I (total dominating) replaced by K_{3,4}; random port assignment
import random,sys
def g6(n,E):
    E={(min(e),max(e)) for e in E};b=[1 if (i,j) in E else 0 for j in range(1,n) for i in range(j)]
    while len(b)%6:b.append(0)
    return chr(63+n)+''.join(chr(63+int(''.join(map(str,b[i:i+6])),2)) for i in range(0,len(b),6))
P=[(i,(i+1)%5) for i in range(5)]+[(5+i,5+(i+2)%5) for i in range(5)]+[(i,i+5) for i in range(5)]
def build(I,rnd):
    n=0;ports={};E=[]
    for v in range(10):
        if v in I:
            o=list(range(n,n+4));i=list(range(n+4,n+7));n+=7;E+=[(a,b) for a in o for b in i];rnd.shuffle(o);ports[v]=o
        else: ports[v]=[n];n+=1
    use={v:0 for v in range(10)}
    def pt(v):
        p=ports[v][use[v]%len(ports[v])];use[v]+=1;return p
    for (u,v) in P: E.append((pt(u),pt(v)))
    for (u,v) in P:
        if u in I or v in I: E.append((pt(u),pt(v)))
    return g6(n,E)
rnd=random.Random(int(sys.argv[1]))
for t in range(int(sys.argv[2])): print(build({0,1,4,5},rnd))
