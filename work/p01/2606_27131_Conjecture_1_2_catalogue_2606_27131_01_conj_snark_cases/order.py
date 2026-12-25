# find edge / vertex orders making plain backtracking small; count nodes
import random
S="0-1 2-3 4-5 6-7 7-8 9-0 10-11 10-4 9-12 3-13 14-8 15-11 16-17 0-16 3-16 18-1 4-19 17-15 12-14 20-17 2-15 12-6 1-2 13-20 5-21 22-14 21-23 10-23 13-22 6-24 19-18 5-20 24-22 11-7 23-18"
E=[tuple(sorted(map(int,e.split('-')))) for e in S.split()]
def colnodes(o,lim=10**9):
    pre=[[j for j in range(i) if set(o[i])&set(o[j])] for i in range(len(o))]
    c=[];cnt=0
    def go():
        nonlocal cnt
        i=len(c)
        assert i<35
        for k in range(3):
            cnt+=1
            if cnt>lim:return
            if all(c[j]!=k for j in pre[i]):
                c.append(k);go();c.pop()
    go();return cnt
def greedy(r):
    o=[];us=[0]*25;L=E[:];r.shuffle(L)
    while L:
        e=max(L,key=lambda e:(us[e[0]]+us[e[1]])+ (us[e[0]]==2)*1.5+(us[e[1]]==2)*1.5)
        L.remove(e);o.append(e);us[e[0]]+=1;us[e[1]]+=1
    return o
r=random.Random(1);best=(10**7,)
for _ in range(3000):
    o=greedy(r);c=colnodes(o,best[0])
    if c<best[0]:best=(c,o)
print(best)
d=[sum(v in e for e in E) for v in range(25)]
def cutnodes(o,maxc,forb,ok):
    pos={v:i for i,v in enumerate(o)}
    pre=[[pos[w] for e in E if v in e for w in e if w!=v and pos[w]<pos[v]] for v in o]
    cnt=0;x=[];fin=[]
    def go(c):
        nonlocal cnt
        i=len(x)
        if i==25:
            fin.append([o[j] for j in range(25) if x[j]]);return
        for k in range(2):
            cnt+=1
            if k and forb and d[o[i]]==2: continue
            c2=c+sum(x[j]!=k for j in pre[i])
            if c2<=maxc: x.append(k);go(c2);x.pop()
    go(0);return cnt,fin
def vgreedy(r):
    o=[r.randrange(25)]
    while len(o)<25:
        L=[v for v in range(25) if v not in o];r.shuffle(L)
        o.append(max(L,key=lambda v:sum(v in e and (e[0] in o or e[1] in o) for e in E)))
    return o
for mc,f in((2,0),(3,1)):
    b=(10**9,)
    for _ in range(40):
        o=vgreedy(r);c,fin=cutnodes(o,mc,f,None)
        if c<b[0]:b=(c,o,fin)
    print(mc,f,b[0],b[1],sorted(b[2],key=len))
