# basis of the span of reached vectors in A+B (words listed shortest first, lexicographic M<D<U)
from trans import *
from fractions import Fraction
P=(1<<61)-1
def reduce(v,B):
    v=dict(v)
    for piv,b in B:
        c=v.get(piv,0)%P
        if c:
            for x,m in b.items():
                t=(v.get(x,0)-c*m)%P
                if t: v[x]=t
                else: v.pop(x,None)
    return {x:m%P for x,m in v.items() if m%P}
def close(steps,N):
    B=[]; front=[('',[Counter({():1}) for _ in steps])]; dims=[];names=[]
    def add(w,vs):
        r=reduce({(i,x):m for i,v in enumerate(vs) for x,m in v.items()},B)
        if not r: return False
        piv=next(iter(r)); inv=pow(r[piv],-1,P); B.append((piv,{x:m*inv%P for x,m in r.items()})); names.append(w); return True
    add(*front[0]); dims.append(1)
    for n in range(N):
        nf=[]
        for w,vs in front:
            for t in 'MDU':
                u=[run(st,t,v) for st,v in zip(steps,vs)]
                if add(w+t,u): nf.append((w+t,u))
        front=nf; dims.append(len(B))
    return dims,names
if __name__=='__main__':
    N=9
    for st in ([stepA],[stepB],[stepA,stepB]):
        d,nm=close(st,N); print(d)
    byl={}
    for w in nm: byl.setdefault(len(w),[]).append(w)
    for l in sorted(byl): print(l,byl[l][:40])
