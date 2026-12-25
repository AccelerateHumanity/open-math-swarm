# independent check: dim of image of S/R in F/(I+gamma_{2c+1}F) equals dim L
import itertools,random,sys
def run(p,c,d,seed,nrel,mind=2,inhom=.15):
    rnd=random.Random(seed)
    def add(u,v,s=1):
        r=dict(u)
        for k,x in v.items():
            t=(r.get(k,0)+s*x)%p
            if t:r[k]=t
            else:r.pop(k,None)
        return r
    def mul(u,v,N):
        r={}
        for a,x in u.items():
            for b,y in v.items():
                if len(a)+len(b)<=N:
                    k=a+b;r[k]=(r.get(k,0)+x*y)%p
        return {k:v for k,v in r.items() if v}
    def br(u,v,N): return add(mul(u,v,N),mul(v,u,N),-1)
    class Sp:
        def __init__(s): s.b={}
        def ins(s,v):
            v=dict(v)
            while v:
                k=min(v)  # shortlex pivot
                if k not in s.b:
                    i=pow(v[k],-1,p); s.b[k]={a:x*i%p for a,x in v.items()}; return True
                v=add(v,s.b[k],-v[k])
            return False
    def ideal(gens,letters,N):
        s=Sp();q=list(gens)
        while q:
            v=q.pop()
            if s.ins(v): q+= [br(v,{l:1},N) for l in letters]
        return s
    Y=[(j,) for j in range(1,d+1)]
    # Lie monomials of S (left normed), and their phi images, F letters 0=a, j=b_j
    phi={y:br({y:1},{(0,):1},2*c) for y in Y}
    def ln(w,m,N):
        r=m[w[0]]
        for l in w[1:]: r=br(r,m[l],N)
        return r
    idm={y:{y:1} for y in Y}
    W=[[tuple([ (x,) for x in w]) for w in itertools.product(range(1,d+1),repeat=e)] for e in range(1,c+1)]
    allw=[w for l in W for w in l]
    S=[ln(w,idm,c) for w in allw]; PS=[ln(w,phi,2*c) for w in allw]
    R=[];PR=[]
    for _ in range(nrel):
        r={};q={}
        for i,w in enumerate(allw):
            if len(w)>=mind or (len(w)==mind-1 and rnd.random()<inhom):
                if rnd.random()<.5:
                    t=rnd.randrange(p); r=add(r,S[i],t); q=add(q,PS[i],t)
        R.append(r);PR.append(q)
    sR=ideal(R,Y,c); base=len(sR.b)
    dimL=sum(sR.ins(v) for v in S)
    sI=ideal(PR,[(0,)]+Y,2*c)
    img=sum(sI.ins(v) for v in PS)
    print(f"p={p} c={c} d={d} nrel={nrel} dimR={base} dimL={dimL} dim image={img}", "OK" if dimL==img else "FAIL",flush=True)
for seed in range(6):
    run(7,3,2,seed,1,3); run(7,3,2,seed,2,3)
for seed in range(4):
    run(7,3,3,seed,3,3,.1); run(7,3,3,seed,2,3,.1); run(11,4,2,seed,2,4,.3)
