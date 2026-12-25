from common import *
import sys
from collections import defaultdict
def word(pi):
    """heavy-first steps -> list (element,label)"""
    w=[];run=[]
    for b in pi:
        if len(b)==1: run.append(b[0]);continue
        up=[c for c in run if c>b[0]]; run=[c for c in run if c<b[0]]
        C=set(up)|{b[-1]}
        w+=[(e,e in C) for e in sorted(up+list(b),reverse=True)]
    return w+[(e,True) for e in run]
def rk(d,w):
    R=[0]*(1<<d)
    seen=0
    n=1<<d
    # rank via greedy: free extension/coloop: compute rank on prefix sets
    R=[0]*n;r=0
    for e,c in w:
        b=1<<(e-1)
        if c: r+=1
        S=seen
        subs=[];s=seen
        while True:
            subs.append(s)
            if s==0: break
            s=(s-1)&seen
        for s in subs: R[s|b]=R[s]+1 if c else min(r,R[s]+1)
        seen|=b
    return R
def flatchain(R,c):
    T=0
    for j,b in enumerate(c):
        U=T|mask(b)
        if R[U]!=j+1 or any(R[T|1<<(e-1)]!=j+1 for e in b): return 0
        T=U
    return 1
if __name__=="__main__":
    d=int(sys.argv[1])
    P=defaultdict(list)
    for pi in maxmin(d): P[len(pi)].append(pi[::-1])
    for r in P:
        Rs=[rk(d,word(p)) for p in P[r]]
        assert len(set(map(tuple,Rs)))==len(Rs)
        E={i:[j for j,s in enumerate(P[r]) if flatchain(R,s)] for i,R in enumerate(Rs)}
        assert all(i in E[i] for i in E)
        # acyclic?
        ind=[0]*len(Rs)
        for i in E:
            for j in E[i]:
                if j!=i: ind[j]+=1
        q=[i for i in E if ind[i]==0];n=0
        while q:
            i=q.pop();n+=1
            for j in E[i]:
                if j!=i:
                    ind[j]-=1
                    if ind[j]==0:q.append(j)
        ed=[(P[r][i],P[r][j]) for i in E for j in E[i] if i!=j]
        print("d",d,"r",r,"acyclic",n==len(Rs),"edges",len(ed),flush=True)
        import random
        W={p:R for p,R in zip(P[r],Rs)}
        full=(1<<d)-1
        def conc(p): return [e for b in p for e in b]
        st={
         'spread':lambda p:sum(b[-1]-b[0] for b in p),
         'summax':lambda p:sum(b[-1] for b in p),'summin':lambda p:sum(b[0] for b in p),
         'maxima':lambda p:sorted(b[-1] for b in p),'maximaR':lambda p:sorted((b[-1] for b in p),reverse=True),
         'minima':lambda p:sorted(b[0] for b in p),'minimaR':lambda p:sorted((b[0] for b in p),reverse=True),
         'sizes':lambda p:[len(b) for b in p],'sizesR':lambda p:[len(b) for b in p][::-1],
         'sq':lambda p:sum(len(b)**2 for b in p),
         'maxseq':lambda p:[b[-1] for b in p],'maxseqR':lambda p:[b[-1] for b in p][::-1],
         'minseq':lambda p:[b[0] for b in p],'minseqR':lambda p:[b[0] for b in p][::-1],
         'nsingle':lambda p:sum(len(b)==1 for b in p),
         'depth':lambda p:sum(j*len(b) for j,b in enumerate(p)),
         'depthw':lambda p:sum(j*sum(b) for j,b in enumerate(p)),
         'inv':lambda p:sum(1 for i in range(len(p)) for j in range(i) for a in p[i] for b in p[j] if a<b),
         'blockrk':lambda p:sum(len(b)*(len(b)-1)*j for j,b in enumerate(p)),
         'wd':lambda p:[(e,c) for e,c in word(p)],'wl':lambda p:[c for e,c in word(p)],
         'csum':lambda p:sum(e for e,c in word(p) if c),
         'cinv':lambda p:sum(1 for i,(e,c) in enumerate(word(p)) for (f,g) in word(p)[:i] if c and not g),
         'nullsum':lambda p:sum(bin(S).count('1')-W[p][S] for S in range(full+1)),
         'lex':lambda p:p,'lexR':lambda p:p[::-1],
         'conc':conc,'concR':lambda p:conc(p)[::-1],
         'rksum':lambda p:sum(W[p]),
         'nbases':lambda p:sum(1 for S in range(full+1) if W[p][S]==r==bin(S).count('1')),
         'lastsize':lambda p:len(p[-1]),'firstsize':lambda p:len(p[0]),
         'pos_n':lambda p:next(j for j,b in enumerate(p) if d in b),'pos_1':lambda p:next(j for j,b in enumerate(p) if 1 in b),
         'nbig':lambda p:sum(len(b)>1 for b in p),
         'firstbig':lambda p:next((j for j,b in enumerate(p) if len(b)>1),99),
         'last':lambda p:p[-1],'first':lambda p:p[0],
        }
        for k in range(1,d): st['F%d'%k]=lambda p,k=k:sum(j for j,b in enumerate(p) for e in b if e>k)
        st['sorted']=lambda p:sorted((len(b) for b in p),reverse=True)
        st['bigmask']=lambda p:sum(2**(d*0)*1<<e for b in p if len(b)>1 for e in b)
        st['sumbig']=lambda p:sum(e for b in p if len(b)>1 for e in b)
        st['sumsing']=lambda p:sum(b[0] for b in p if len(b)==1)
        st['bigsizes']=lambda p:[len(b) for b in p if len(b)>1]
        key=lambda p:st[sys.argv[2]](p)
        if len(sys.argv)>2:
            ed=[(a,b) for a,b in ed if all(st[k](a)==st[k](b) for k in sys.argv[2:])]
            print('residual',len(ed),ed[:12])
        for nm,f in st.items():
            v={p:f(p) for p in P[r]}
            lt=sum(v[b]<v[a] for a,b in ed);gt=sum(v[b]>v[a] for a,b in ed)
            if ed and (lt==0 or gt==0): print("   ",nm,"sigma<pi:",lt,"sigma>pi:",gt,"eq",len(ed)-lt-gt)
