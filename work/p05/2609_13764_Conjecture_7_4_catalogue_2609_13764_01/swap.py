# centre swaps on boxed 2143 occurrences: which potentials drop?
from itertools import permutations
from collections import Counter,defaultdict
import random,sys
def J(p,r):
    o=[]
    for i in range(len(p)):
        o.append(2*p[i]-1)
        if i<len(r): o.append(2*r[i])
    return o
def occs(s):
    n=len(s);O=[]
    for i in range(n):
        for l in range(i+3,n):
            b,c=s[i],s[l]
            if b>=c: continue
            I=s[i+1:l]
            if any(b<x<c for x in I): continue
            lo=[x for x in I if x<b]; hi=[x for x in I if x>c]
            if lo and hi:
                a=max(lo);d=min(hi);j=s.index(a);k=s.index(d)
                if j<k: O.append((i,j,k,l))
    return O
def covers(s):
    E=[]
    for i in range(len(s)):
        m=10**9
        for j in range(i+1,len(s)):
            if s[i]<s[j]<m: E.append((j-i,s[j]-s[i]));m=s[j]
    return E
def pots(s):
    E=covers(s);D=covers([-x for x in s])
    P={}
    P['n12']=len(E);P['n21']=len(D);P['nboth']=len(E)+len(D)
    P['len']=sum(a+b for a,b in E);P['len21']=sum(a+b for a,b in D)
    P['area']=sum(a*b for a,b in E);P['sq']=sum(a*a+b*b for a,b in E);P['min']=sum(min(a,b) for a,b in E)
    P['lenboth']=P['len']+P['len21'];P['dx']=sum(a for a,b in E);P['dy']=sum(b for a,b in E)
    P['occ']=len(occs(s))
    return P
res=defaultdict(Counter)
def handle(s):
    O=occs(s)
    if not O: return
    P0=pots(s); anyocc=defaultdict(bool); allocc=defaultdict(lambda:True); every=defaultdict(lambda:True)
    for (i,j,k,l) in O:
        good=defaultdict(bool)
        for col in range(j,k+1):
            if col%2==0: continue
            for row in range(s[i],s[l]+1):
                if row%2: continue
                x=s.index(row);t=s[:];t[x],t[col]=t[col],t[x]
                P=pots(t)
                for q in P:
                    if P[q]<P0[q]: good[q]=True
                    else: every[q]=False
        for q in P0:
            if good[q]: anyocc[q]=True
            else: allocc[q]=False
    for q in P0: res[q]['some swap at some occ']+=anyocc[q];res[q]['some swap at every occ']+=allocc[q];res[q]['every swap']+=every[q]
    res['tot']['N']+=1
for m in (4,5):
    for p in permutations(range(1,m+1)):
        for r in permutations(range(1,m)): handle(J(p,r))
random.seed(1)
def dump(t):
    print(t,res['tot']['N'])
    for q in res:
        if q!='tot': print('  ',q,dict(res[q]))
    res.clear()
dump('m=4,5 exhaustive')
for m in (6,8,10):
    for _ in range(1500):
        handle(J(random.sample(range(1,m+1),m),random.sample(range(1,m),m-1)))
    dump('random m=%d'%m)
