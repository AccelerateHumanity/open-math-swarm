# Which q/p satisfy: p*L - q*n bounded over all C6-free Halin graphs?  Works on the finite state graph (all n at once).
import sys
sys.argv=['x','6','1']+sys.argv[1:]
exec(open('dp.py').read().split('best={}')[0])
from fractions import Fraction as Fr
# reachable states and transitions
Ts={leaf}; Ps=[set(),set(),set()]; init=[];trans=[];fin=[]   # Ps index k-1, k=1,2,3+
done=set()
ch=True
tl=[leaf]; seenpairs=set(); P1=[]; 
from collections import deque
q=deque([('T',leaf)]); Tn=[];Pn=[];seen={('T',leaf)}
def push(x):
    if x not in seen: seen.add(x); q.append(x)
def pair(P,t):
    (_,k,p)=P; e=ext(p,t)
    if e:
        x=('P',min(3,k+1),e); trans.append((P,('T',t),x)); push(x)
while q:
    x=q.popleft()
    if x[0]=='T':
        Tn.append(x); y=('P',1,start(x[1])); init.append((x,y)); push(y)
        for P in Pn: pair(P,x[1])
    else:
        Pn.append(x); k,p=x[1],x[2]
        for t in Tn: pair(x,t[1])
        if k>=2:
            y=('T',(p[0],p[1],p[3])); fin.append((x,y)); push(y)
print('tree states',len(Tn),'partial',len(Pn),'trans',len(trans),flush=True)
closing=[P for P in Pn if P[1]==3 and not P[2][3]>>5&1]
# keep only states that occur in some derivation of a closed C6-free Halin graph (others are dead ends)
co=set(closing); ch=True
while ch:
    m=len(co)
    for a,b,y in trans:
        if y in co: co.add(a); co.add(b)
    for x,y in init+fin:
        if y in co: co.add(x)
    ch=len(co)>m
init=[e for e in init if e[1] in co]; fin=[e for e in fin if e[1] in co]; trans=[e for e in trans if e[2] in co]
print('co-reachable: tree',sum(x[0]=='T' for x in co),'partial',sum(x[0]=='P' for x in co),'trans',len(trans),flush=True)
def run(p,qq,rounds=400):
    f={('T',leaf):(p-qq)}; 
    for r in range(rounds):
        c=False
        def up(k,v):
            nonlocal c
            if v>f.get(k,-10**9): f[k]=v;c=True
        for x,y in init:
            if x in f: up(y,f[x]-qq)
        for a,b,y in trans:
            if a in f and b in f: up(y,f[a]+f[b])
        for x,y in fin:
            if x in f: up(y,f[x])
        if not c: return r,max(f[P] for P in closing if P in f)
        if max(f.values())>60*max(p,qq): return None
    return 'undecided'
if __name__=='__main__':
    for a in [(3,2),(20,13),(25,16),(8,5),(21,13),(13,8),(18,11),(23,14),(28,17),(33,20),(38,23),(43,26),(5,3)]:
        print('L/n <=',a[1],'/',a[0],'=',a[1]/a[0],'->',run(*a),flush=True)
