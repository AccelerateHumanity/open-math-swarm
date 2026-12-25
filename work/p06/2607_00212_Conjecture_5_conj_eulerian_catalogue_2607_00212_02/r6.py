import itertools
from recipes import *
from recipes2 import fam,merge
from r5 import cover
# multi-visit version: d has visits 4,E1,E2 (both = 2 mod 3); A=3; reflections only, one reversal of a repeated pair
def appm(I,s,t):
    f=lambda x: s+t-x if s<=x<=t else x
    return {k:tuple(sorted(map(f,v))) for k,v in I.items()}
def chk(I,m,r):
    rev,(n1,i1,o1),(n2,i2,o2)=r
    if rev: I=appm(I,I[rev[0]][rev[1]],I[rev[0]][rev[2]])
    p=I[n1][i1]+o1;q=I[n2][i2]+o2
    if not(0<=p<q<m) or (2*(q-p)-m)%3: return False
    return any(P1(m,p,q,s) for j,s in enumerate(I[n1]) if j!=i1) and any(Q1(m,p,q,s) for j,s in enumerate(I[n2]) if j!=i2)
cl={}
for m in (16,19,22,25):
    for E1 in range(5,m,3):
        for E2 in range(E1+3,m,3):
            for B in range(5,m):
                for C in range(5,m):
                    if len({B,C,E1,E2})==4: cl.setdefault((B%3,C%3,order((B,'B'),(C,'C'),(E1,'E'),(E2,'F'))),[]).append(({'a':(0,3),'b':(1,B),'c':(2,C),'d':(4,E1,E2)},m))
vis=[(n,i) for n in 'abc' for i in(0,1)]+[('d',i) for i in range(3)]
ed=[v+(o,) for v in vis for o in(0,-1)]
def go(revs,filt):
    left=[];used={}
    for k,v in sorted(cl.items()):
        if not filt(k): continue
        ok=[r for r in itertools.product(revs,ed,ed) if all(chk(I,m,r) for I,m in v)]
        if not ok: left.append(k)
        for r in ok: used.setdefault(r,set()).add(k)
    print("left",left); S=set().union(*used.values()) if used else set()
    while S:
        r=max(used,key=lambda r:(len(used[r]&S),r[0] is None,str(r))); print(r,len(used[r]&S),sorted(used[r]&S)[:9]); S-=used[r]
if __name__=="__main__":
    print("d three visits");go([None],lambda k:True)
    go([None]+[(n,0,1) for n in 'abc']+[('d',0,1),('d',0,2),('d',1,2)],lambda k:True)
