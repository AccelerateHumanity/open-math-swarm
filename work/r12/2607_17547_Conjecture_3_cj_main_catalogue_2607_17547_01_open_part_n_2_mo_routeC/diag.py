from sq import *
import sys
# why is the cap infeasible: count available cells per row/col/sym, max matching/propagation
for h in (51,50):
    A=params(h)['p']+2;B=4;C=A;E=4;n=2*h
    print(h,[(r,max(delta(h,r,c) for c in range(n))) for r in range(15)],check(h))
    for u in range(-4,16):
        F={r:(r+u)%n for r in range(A,h-B)}; F.update({r:(r+u+1)%n for r in range(h+C,n-E)})
        cols=set(F.values()); syms={(r+c)%n for r,c in F.items()}
        bad=[r for r,c in F.items() if delta(h,r,c)]
        x={}
        for r in range(n):
            if r in F: continue
            for c in range(n):
                s=(r+c+delta(h,r,c))%n
                if c in cols or s in syms: continue
                x[r,c]=s
        # unit propagation
        X=dict(x); fixed=[]
        while 1:
            G={}
            for (r,c),s in X.items():
                for k in(('r',r),('c',c),('s',s)): G.setdefault(k,[]).append((r,c))
            need=3*(n-len(F)-len(fixed))
            if len(G)<need: st='dead';break
            un=[v[0] for v in G.values() if len(v)==1]
            if not un: st='open';break
            r,c=un[0]; s=X[r,c]; fixed.append((r,c,s)); X={k:t for k,t in X.items() if k[0]!=r and k[1]!=c and t!=s}
        print(h,u,'bad',bad,len(cols),len(syms),len(F),'cells',len(x),st,len(fixed),[e in x for e in specials(h)],fixed[:12])
