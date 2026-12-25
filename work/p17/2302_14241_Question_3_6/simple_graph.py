"""Theorem B: simple graph = hub h with m leaves, path v1..v_t,h, extra vertex w~v1,v2. Exact law, leaves lumped.
State: position ('L' light i / 'h' / leaf), light mask, hub seen, number of distinct leaves seen."""
from fractions import Fraction as F
from math import comb
def law(tt,m,s):
    # light vertices 0..tt-1 path, tt = w ; hub 'h'; leaf 'l'
    adj={i:[] for i in range(tt+1)}
    for i in range(tt-1): adj[i].append(i+1); adj[i+1].append(i)
    adj[tt-1].append('h'); adj[tt]+=[0,1]; adj[0].append(tt); adj[1].append(tt)
    E2=sum(len(a) for a in adj.values())+2*m+1
    cur={(i,1<<i,0,0):F(len(adj[i]),E2) for i in adj}
    cur['h',0,1,0]=F(m+1,E2); cur['l',0,0,1]=F(m,E2)
    for _ in range(s):
        new={}
        def add(k,p):
            if p: new[k]=new.get(k,0)+p
        for (x,M,H,l),p in cur.items():
            if x=='h':
                add((tt-1,M|1<<(tt-1),1,l),p/(m+1)); add(('l',M,1,l),p*F(l,m+1)); add(('l',M,1,l+1),p*F(m-l,m+1))
            elif x=='l': add(('h',M,1,l),p)
            else:
                for y in adj[x]:
                    if y=='h': add(('h',M,1,l),p/len(adj[x]))
                    else: add((y,M|1<<y,H,l),p/len(adj[x]))
        cur=new
    out={}
    for (x,M,H,l),p in cur.items(): out[M,H,l]=out.get((M,H,l),0)+p
    return out
def compare(ts,m,y):
    t=sum(ts); one=sum(p for (M,H,l),p in law(t,m,t).items() if bin(M).count('1')+H+l>=y)
    A,B=law(t,m,ts[0]),law(t,m,ts[1]); many=0
    for (M,H,a),p in A.items():
        for (N,I,b),q in B.items():
            need=y-bin(M|N).count('1')-(H|I)
            if a+b<need: continue
            many+=p*q*sum(F(comb(a,j)*comb(m-a,b-j),comb(m,b)) for j in range(0,min(a,b)+1) if a+b-j>=need)
    return many,one
if __name__=="__main__":
  for m in (100,1000,10**4,10**5,10**6,10**7):
      a,b=compare((5,5),m,11); print("simple graph, t=(5,5), y=11, m=",m,float(a),float(b),"fails:",a<b, flush=True)
      if a<b: break
