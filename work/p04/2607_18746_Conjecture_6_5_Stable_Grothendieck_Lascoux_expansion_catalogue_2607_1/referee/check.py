"""Independent referee check: explicit beta exponent (last slot), pipe-dream Grothendiecks, no use of the claimed algorithm
for the expansion itself; the affine pattern is read off from data and tested on all N in a window."""
import itertools,sys
from collections import defaultdict
def clean(f): return {k:v for k,v in f.items() if v}
def ddiv(f,i):           # exact (f-s f)/(x_i-x_{i+1}) by monomials
    r=defaultdict(int)
    for k,v in f.items():
        a,b=k[i],k[i+1]
        for c in range(min(a,b),max(a,b)):
            q=list(k); q[i]=c; q[i+1]=a+b-1-c; r[tuple(q)]+= v if a>b else -v
    return clean(r)
def op(f,i,las):
    r=defaultdict(int)
    for k,v in f.items():
        q=list(k); q[i]+=las; r[tuple(q)]+=v
        q[i+1]+=1; q[-1]+=1; r[tuple(q)]+=v
    return ddiv(r,i)
def dominv(code):        # one-line values
    c=list(code); n=max(c[i]+i+1 for i in range(len(c))); n=max(n,len(c)); c+=[0]*(n-len(c)); av=list(range(1,n+1))
    return [av.pop(x) for x in c]
def groth(code):
    h=len(code); w=dominv(code)[:h]; word=[]
    ch=True
    while ch:
        ch=False
        for i in range(h-2,-1,-1):
            if w[i]<w[i+1]: w[i],w[i+1]=w[i+1],w[i]; word.append(i); ch=True
    f={tuple(x-1 for x in w)+(0,):1}
    for i in reversed(word): f=op(f,i,0)
    return f
def pipe(code):          # Fomin-Kirillov: sum over 0-Hecke subwords of the staircase
    w=dominv(code); n=len(w); st={(tuple(range(1,n+1)),(0,)*(n+1)):1}
    for r in range(n-1):
        for s in range(n-1,r,-1):   # row r+1, simple reflection s (1-based)
            new=defaultdict(int)
            for (v,e),c in st.items():
                new[v,e]+=c; q=list(e); q[r]+=1
                if v[s-1]<v[s]: u=list(v); u[s-1],u[s]=u[s],u[s-1]; new[tuple(u),tuple(q)]+=c
                else: q[-1]+=1; new[v,tuple(q)]+=c
            st=new
    h=len(code); out={}
    for (v,e),c in st.items():
        if list(v)==w:
            assert not any(e[h:n]); out[e[:h]+(e[-1],)]=c
    return out
M={}
def L(a):
    if a not in M:
        for i in range(len(a)-1):
            if a[i]<a[i+1]: b=list(a); b[i],b[i+1]=b[i+1],b[i]; M[a]=op(L(tuple(b)),i,1); break
        else: M[a]={a+(0,):1}
    return M[a]
def inv(a): return sum(a[i]<a[j] for i in range(len(a)) for j in range(i+1,len(a)))
def expand(f):
    f=dict(f); out=defaultdict(int)
    while f:
        k=max(f,key=lambda k:(-sum(k[:-1]),sorted(k[:-1],reverse=True),inv(k[:-1])))
        c=f[k]; out[k]+=c
        for t,v in L(k[:-1]).items():
            q=t[:-1]+(t[-1]+k[-1],); z=f.get(q,0)-c*v
            if z: f[q]=z
            else: f.pop(q,None)
    return dict(out)
def affine(al,ze,lo,hi):
    E={N:expand(groth([N*a+z for a,z in zip(al,ze)])) for N in range(lo,hi+1)}
    assert all(v>0 for e in E.values() for v in e.values())
    G=set(itertools.permutations(al)); surv=[]
    for k,c in E[lo].items():
        for g in G:
            if all(E[N].get(tuple(x+(N-lo)*y for x,y in zip(k,g))+(k[-1],))==c for N in E): surv.append((k,g))
    # some choice of slope per term must be a bijection for every N
    ks=set(k for k,_ in surv)
    ok=len(ks)==len(E[lo]) and len(set(map(len,E.values())))==1
    if ok:
        def rec(ts,used):
            if not ts: return True
            k=ts[0]
            for kk,g in surv:
                if kk==k and tuple(x+(hi-lo)*y for x,y in zip(k,g)) not in used and rec(ts[1:],used|{tuple(x+(hi-lo)*y for x,y in zip(k,g))}): return True
            return False
        ok=rec(sorted(ks,key=lambda k:sum(kk==k for kk,_ in surv)),frozenset())
    return ok,len(E[hi])
if __name__=="__main__":
    n=0
    for c in itertools.product(range(4),range(3),range(2)):
        assert groth(c)==pipe(c),c; n+=1
    for c in [(2,0,2),(0,2,2),(2,0,1,2),(0,2,0,2),(1,0,0,3)]: assert groth(c)==pipe(c),c; n+=1
    print("pipe dreams = operators:",n)
    print("2143:",{N:expand(groth((N,0,N))) for N in (1,2,3)})
    bad=[];tot=0
    for c in itertools.product(range(4),range(3),range(2)):
        ok,t=affine(c,(0,0,0),2,6); tot+=1
        if not ok: bad.append(c)
    print("S4",tot,"bad",bad,flush=True)
    bad=[];tot=0
    for a in itertools.product(range(3),repeat=3):
        for z in itertools.product((-1,0,2),repeat=3):
            if any(x==0 and y<0 for x,y in zip(a,z)) : continue
            ok,t=affine(a,z,4,6); tot+=1
            if not ok: bad.append((a,z))
    print("affine families",tot,"bad",bad,flush=True)
    bad=[];tot=0
    for c in itertools.product(range(3),range(3),range(3),range(1,2)):
        if sum(c)>5: continue
        ok,t=affine(c,(0,)*4,2,4); tot+=1; M.clear()
        if not ok: bad.append(c)
    print("S5 part",tot,"bad",bad)
