"""From closed theta-free sets (argv1) make many paths e->s_theta (flag program), take A = indecomposables of cl(labels),
and look for one fundamental orbit in which the A-descents from w_j never meet s_theta(w_j)."""
import sys,random,subprocess
from ver import *
from collections import deque
random.seed(int(sys.argv[2])); REP=int(sys.argv[3])
L=[l.split() for l in open(sys.argv[1])]; inp=[]
for l in L:
    for _ in range(REP): random.shuffle(l); inp.append(" ".join(l))
o=subprocess.run(["/root/lab/tmp/flag42","2000000","12345678"],input="\n".join(inp)+"\n",capture_output=True,text=True).stdout
P={tuple(l.split()[1:]) for l in o.splitlines() if l.startswith("PATH")}; print(len(P),"paths")
F=lambda r:tuple(sum(r[j]*G[j][i] for j in range(n)) for i in range(n))
def reach(A,lam,cap=3000):
    FA=[(a,F(a)) for a in A]; seen={lam}; q=[lam]
    while q:
        m=q.pop()
        for a,f in FA:
            p=sum(x*y for x,y in zip(m,a))
            if p>0:
                u=tuple(x-p*y for x,y in zip(m,f))
                if u not in seen:
                    seen.add(u); q.append(u)
                    if len(seen)>cap:return seen
    return seen
done=set(); res=[]
for p in P:
    p=[tuple(map(int,x)) for x in p]; C=closure(p)
    A=tuple(sorted(x for x in C if not any(ip(x,y)==1 and tuple(a-b for a,b in zip(x,y)) in C for y in C)))
    if A in done or th in C: continue
    done.add(A)
    for j in range(8):
        lam=I[j]; c=th[j]; tg=tuple(x-c*y for x,y in zip(lam,F(th)))
        s=reach(A,lam)
        if len(s)<=3000 and tg not in s:
            res.append((len(s),len(A),j+1,len(set(p)-set(A)),len(C),A,p))
res.sort(key=lambda r:r[:4])
for r in res[:12]:
    print(r[:5],"A="," ".join("".join(map(str,x)) for x in r[5]),"PATH"," ".join("".join(map(str,x)) for x in r[6]),check(r[6]))
print("candidates",len(res))
