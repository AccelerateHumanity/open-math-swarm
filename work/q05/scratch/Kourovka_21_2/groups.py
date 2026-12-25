import json
from fractions import Fraction as Fr
from math import factorial,lcm
from sympy import factorint,n_order
from alt import orders,SP
def ok(L):
    name,N,cnt,_=L
    cnt=dict((a,b) for a,b in cnt); assert sum(cnt.values())==N
    w=set(cnt); fac=factorint(N); pr=list(fac)
    sing={s:sum(c for o,c in cnt.items() if o%s==0) for s in pr}
    # prime graph (orders set is divisor closed)
    adj=lambda a,b:a*b in w
    # how the top nonabelian factor T is obtained
    badperf=[s for s in pr if not Fr(sing[s],N)<1-Fr(1,s)]
    big=[p for p in pr if fac[p]==1]
    Pi=[]
    for p in sorted(big,reverse=True):
        if all(not adj(p,x) and (p-1)%x and (x-1)%p for x in Pi):Pi.append(p)
    if badperf and len(Pi)<2: return ["METHOD FAILS",badperf,Pi]
    out=[]
    c0=[(k,o) for k,o in SP.items()]+list(orders(10**9,fac))+[(f"A{n}",factorial(n)//2) for n in range(5,40)]
    if N%17971200==0:c0.append(("Tits",17971200))
    seen=set()
    for nm,o in c0:
        if o<60 or N%o or o==N or (nm,o) in seen or nm in("S4(2)","G2(2)","R(3)","Sz(2)"):continue
        seen.add((nm,o))
        ft=factorint(o)
        # prime graph test on T using exact tests on L2(q) not needed
        if badperf and any(p not in ft for p in Pi): continue
        c=N//o
        # in method Pi, |C| = c/|G:CH| ; G/C <= Aut T, treated by allowing any divisor index u of c with u | |Out| (crude: u<=200, print)
        for u in ([1] if not badperf else [u for u in range(1,201) if c%u==0]):
            cc=c//u
            if cc==1:
                out.append((nm,"|C|=1 index",u)); continue
            fc=factorint(cc)
            kill=False
            nonab = any(s!=2 and not adj(2,s) for s in ft)   # no nonabelian chief factor in C (T centralises it)
            if not nonab and cc%4==0 and cc>=60: 
                out.append((nm,"nonabelian U possible",cc)); continue
            jm=0
            while 60**(jm+1)<=cc:jm+=1
            if jm>=5 and factorial(jm)%o==0: out.append((nm,"wreath"));continue
            for r,a in fc.items():
                S=[s for s in ft if s!=r and not adj(r,s)]
                if S:
                    e=lcm(*[n_order(r,s) for s in S])
                    if a%e: kill=True;break
                    g=1
                    for i in range(a): g*=r**a-r**i
                    if g%o: kill=True;break
            if not kill: out.append((nm,u,fc))
    return ["perfect" if not badperf else f"Pi={Pi}",out]
for l in open('tables.txt'):
    if l.startswith('['):
        L=json.loads(l); print(L[0],L[1],*ok(L),flush=True)
