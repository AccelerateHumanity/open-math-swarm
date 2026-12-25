import itertools,pickle,sys,collections,subprocess
N=int(sys.argv[1]); H=pickle.load(open(sys.argv[2],'rb')); out=sys.argv[3]
def TT(n): return list(itertools.combinations(range(n),3))
TS={n:TT(n) for n in range(0,8)}; IX={n:{t:a for a,t in enumerate(TS[n])} for n in TS}
def sub(h,vs):  # induced structure on ordered tuple vs of points of an N-structure
    inv={v:i for i,v in enumerate(vs)}; inv[-1]=-1; I=IX[N]
    return tuple(inv[h[I[tuple(sorted((vs[a],vs[b],vs[c])))]]] for a,b,c in TS[len(vs)])
canc={}
def flagcanon(f,s,m):
    k=(s,m,f)
    if k in canc: return canc[k]
    best=None; I=IX[m]
    for p in itertools.permutations(range(s,m)):
        q=tuple(range(s))+p; inv={v:i for i,v in enumerate(q)}; inv[-1]=-1
        r=tuple(inv[f[I[tuple(sorted((q[a],q[b],q[c])))]]] for a,b,c in TS[m])
        if best is None or r<best: best=r
    canc[k]=best; return best
def typecanon(vs,h):
    return min((sub(h,p),p) for p in itertools.permutations(vs))
blocks={} # type -> {flag:index}
rows=[]
for hi,h in enumerate(H):
    cnt=collections.Counter()
    for s in range(N%2,N-1,2):
        m=(N+s)//2; u=m-s
        for R in itertools.combinations(range(N),s):
            tc=min(sub(h,p) for p in itertools.permutations(R)) if s>2 else ()
            roots=[p for p in itertools.permutations(R) if s<=2 or sub(h,p)==tc]
            rest=[x for x in range(N) if x not in R]
            w=1.0/len(roots)
            for p in roots:
                fl=blocks.setdefault((s,tc),{})
                for A in itertools.combinations(rest,u):
                    B=[x for x in rest if x not in A]
                    a=fl.setdefault(flagcanon(sub(h,p+A),s,m),len(fl)); b=fl.setdefault(flagcanon(sub(h,p+tuple(B)),s,m),len(fl))
                    if a<=b: cnt[(s,tc),a,b]+=w/(1 if a==b else 1)
    rows.append(cnt)
keys=list(blocks); print('H',len(H),'blocks',[(k[0],len(blocks[k])) for k in keys])
nt=len(TS[N]); K=len(H)
# csdp primal form: max tr(C X), tr(A_i X)=b_i.  X=(Q blocks, diag slack_H, lam+,lam-); constraint: <Q,C_H>+s_H+lam = d(H)
with open(out,'w') as f:
    f.write(f"{K}\n{len(keys)+1}\n"+" ".join(str(len(blocks[k])) for k in keys)+f" -{K+2}\n")
    f.write(" ".join(repr(sum(v>=0 for v in h)/nt) for h in H)+"\n")
    nb=len(keys)+1; f.write(f"0 {nb} {K+1} {K+1} 1.0\n0 {nb} {K+2} {K+2} -1.0\n")
    kn={k:i+1 for i,k in enumerate(keys)}
    for i,c in enumerate(rows):
        for (k,a,b),w in c.items(): f.write(f"{i+1} {kn[k]} {a+1} {b+1} {w*(1 if a==b else .5)*0.1!r}\n")
        f.write(f"{i+1} {nb} {i+1} {i+1} 1.0\n{i+1} {nb} {K+1} {K+1} 1.0\n{i+1} {nb} {K+2} {K+2} -1.0\n")
pickle.dump((keys,blocks,rows),open(out+'.pkl','wb'))
