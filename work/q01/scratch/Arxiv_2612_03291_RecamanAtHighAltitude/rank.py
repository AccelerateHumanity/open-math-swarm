# test linear-independence mechanisms for witnessed rises vs descents
import random,sys
def data(w):
    u=[0]
    for c in w:u.append(u[-1]+(1 if c=='+' else -1))
    A=[0]
    for x in u:A.append(A[-1]+x)
    pos={}
    res={}
    n=len(w);first={}
    # key (r, A_s - r s)
    desc=[i for i in range(n) if w[i]=='-']
    run=[0]*(n+1)
    for i in range(n):run[i+1]=run[i]+(w[i]=='-')
    byh={}
    for t in range(n):
        if w[t]=='+':
            r=u[t]-1
            S=[s for s in byh.get(r,()) if A[t]-A[s]-r*(t-s)==-1]
            if S:res[t]=(r,S)
        byh.setdefault(u[t],[]).append(t)
    return u,desc,run,res
def rank_mod(rows,p):
    rows=[r[:] for r in rows];rk=0
    if not rows:return 0
    m=len(rows[0])
    for c in range(m):
        pv=next((i for i in range(rk,len(rows)) if rows[i][c]%p),None)
        if pv is None:continue
        rows[rk],rows[pv]=rows[pv],rows[rk]
        inv=pow(rows[rk][c],-1,p)
        for i in range(rk+1,len(rows)):
            f=rows[i][c]*inv%p
            if f:rows[i]=[(a-f*b)%p for a,b in zip(rows[i],rows[rk])]
        rk+=1
        if rk==len(rows):break
    return rk
P=1000003
def analyse(w):
    u,desc,run,res=data(w);D=len(desc)
    W=len(res);out={}
    for name,pick in(('near',-1),('far',0)):
        E=[(run[S[pick]],run[t],r) for t,(r,S) in res.items()]
        F2=[[1 if j<=i<k else 0 for i in range(D)] for j,k,r in E]
        V=[[2*(u[desc[i]]-r)-1 if j<=i<k else 0 for i in range(D)] for j,k,r in E]
        H=[[(u[desc[i]]-r) if j<=i<k else 0 for i in range(D)] for j,k,r in E]
        out[name]=(rank_mod(F2,2),rank_mod(F2,P),rank_mod(V,P),rank_mod(H,P))
    allp=sum(len(S) for r,S in res.values())
    return W,D,allp,out
if __name__=='__main__':
    from itertools import product
    fails={}
    def chk(w):
        W,D,al,o=analyse(w)
        if W>D:print('COUNTEREXAMPLE',w)
        if al>D and 'pairs' not in fails:fails['pairs']=w;print('pairs>D',w,al,D)
        for nm,rs in o.items():
            for q,x in enumerate(rs):
                if x<W and (nm,q) not in fails:
                    fails[nm,q]=w;print('dependent',nm,q,w,'W',W,'D',D,'rk',x,flush=True)
    for n in range(1,17):
        for w in product('-+',repeat=n):chk(w if 0 else ''.join(w))
    print('short done',flush=True)
    # greedy-ish long words: go up if witnessed, random flips
    random.seed(1)
    for trial in range(3000):
        n=random.choice([30,50,80]);w='';pr=random.choice([0,.05,.1,.2,.35])
        for _ in range(n):
            u,desc,run,res=data(w+'+')
            f=len(w) in res
            if random.random()<pr:f=not f
            w+='+' if f else '-'
        chk(w)
    print('fails',fails.keys())
