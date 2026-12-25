"""Checks every step of the proof of the stable Grothendieck-Lascoux expansion (exact integer arithmetic).
Polynomials: dict exponent-tuple -> int, beta=1; the exponent of beta is recovered from degrees (deg beta = -1).
"""
import itertools, sys, random
def add(f,g,c=1):
    r=dict(f)
    for k,v in g.items():
        t=r.get(k,0)+c*v
        if t: r[k]=t
        else: r.pop(k,None)
    return r
def mul(f,g):
    r={}
    for a,c in f.items():
        for b,d in g.items():
            k=tuple(x+y for x,y in zip(a,b)); r[k]=r.get(k,0)+c*d
    return {k:v for k,v in r.items() if v}
def sw(a,i): a=list(a); a[i],a[i+1]=a[i+1],a[i]; return tuple(a)
def s(f,i): return {sw(k,i):v for k,v in f.items()}
def dd(f,i):
    r={}
    for k,v in f.items():
        a,b=k[i],k[i+1]
        if a==b: continue
        lo,n,sg=min(a,b),abs(a-b),(1 if a>b else -1)
        for t in range(n):
            q=list(k); q[i]=lo+n-1-t; q[i+1]=lo+t; q=tuple(q); r[q]=r.get(q,0)+sg*v
    return {k:v for k,v in r.items() if v}
def E(h,*idx): return tuple(sum(1 for j in idx if j==t) for t in range(h))
def one_beta(h,i): return {E(h):1,E(h,i+1):1}           # 1+beta x_{i+1}
def m(h,i): return {E(h,i):1,E(h,i,i+1):1}              # x_i(1+beta x_{i+1})
def D(f,i,h): return dd(mul(one_beta(h,i),f),i)         # Grothendieck operator
def p(f,i,h): return dd(mul(m(h,i),f),i)                # Lascoux operator
LC={}
def L(a):
    if a in LC: return LC[a]
    for i in range(len(a)-1):
        if a[i]<a[i+1]: r=p(L(sw(a,i)),i,len(a)); break
    else: r={a:1}
    LC[a]=r; return r
def linv(a): return sum(a[i]<a[j] for i in range(len(a)) for j in range(i+1,len(a)))
def expand(f):
    """L-expansion: lowest degree, then lexicographically largest sorted exponent, then largest inversion number"""
    out={}
    while f:
        d=min(map(sum,f)); k=max((k for k in f if sum(k)==d),key=lambda k:(sorted(k,reverse=True),linv(k)))
        c=f[k]; out[k]=c; f=add(f,L(k),-c)
    return out
def perm_from_code(c):
    c=list(c); n=max([len(c)]+[c[i]+i+1 for i in range(len(c))]); c+=[0]*(n-len(c))
    av=list(range(1,n+1)); return [av.pop(x) for x in c]
def groth(c):
    """from the definition: go up from w to w0 by ascents; keeps only variables that occur"""
    w=perm_from_code(c); n=len(w); word=[]
    while True:
        for i in range(n-1):
            if w[i]<w[i+1]: w[i],w[i+1]=w[i+1],w[i]; word.append(i); break
        else: break
    f={tuple(range(n-1,-1,-1)):1}
    for i in reversed(word): f=D(f,i,n)
    return f
def sorting(c):
    """lemma: word (left to right) and dominant exponent"""
    h=len(c); w=perm_from_code(c)[:h]; word=[]
    while True:
        for i in range(h-1):
            if w[i]<w[i+1]: w[i],w[i+1]=w[i+1],w[i]; word.append(i); break
        else: break
    return word,tuple(x-1 for x in w)
def groth_fast(c):
    word,e=sorting(c); f={e:1}
    for i in reversed(word): f=D(f,i,len(c))
    return f
def dem(v,i):
    """v*s_i in the 0-Hecke monoid; v = one-line tuple; p_v p_i"""
    return sw(v,i) if v[i]<v[i+1] else v
def act(v,a):
    r=[0]*len(a)
    for j,x in enumerate(v): r[x]=a[j]
    return tuple(r)
def predict(code):
    """the algorithm in the proof; returns list of (coeff, beta exponent offset, gamma, delta) valid for N>>0"""
    h=len(code); S=30
    w1,e1=sorting([S*x for x in code]); w2,e2=sorting([(S+1)*x for x in code]); assert w1==w2
    a=tuple(y-x for x,y in zip(e1,e2)); b=tuple(x-S*y for x,y in zip(e1,a))
    assert sorted(a,reverse=True)==list(a)==sorted(code,reverse=True)
    N0=0
    while any(N0*x+y<0 for x,y in zip(a,b)): N0+=1
    k=len(w1); I=tuple(range(h)); st={I:{E(h):1}}
    for i in w1:
        q={tuple(int(t!=i) for t in range(h)):1}; new={}
        for v,g in st.items():
            new[dem(v,i)]=add(new.get(dem(v,i),{}),mul(s(g,i),q))
            new[v]=add(new.get(v,{}),mul(mul(dd(g,i),m(h,i)),q))
        st=new
    F={tuple(N0*x+y for x,y in zip(a,b)):1}
    blocks=[]; j=0
    while j<h:
        e=j
        while e<h and a[e]==a[j]: e+=1
        blocks.append((j,e)); j=e
    res={}
    def blockL(d):
        r={():1}
        for x,y in blocks:
            r={u+t:c*z for u,c in r.items() for t,z in L(d[x:y]).items()}
        return r
    for v,g in st.items():
        f=mul(g,F)
        while f:
            dg=min(map(sum,f))
            d=max((t for t in f if sum(t)==dg),key=lambda t:[(sorted(t[x:y],reverse=True),linv(t[x:y])) for x,y in blocks])
            c=f[d]; f=add(f,blockL(d),-c)
            # d = z(dominant in blocks): word of z
            u=d; z=v; wd=[]
            while True:
                for x,y in blocks:
                    i=next((i for i in range(x,y-1) if u[i]<u[i+1]),None)
                    if i is not None: break
                if i is None: break
                u=sw(u,i); z=dem(z,i)
            key=(act(z,a),act(z,u)); res[key]=res.get(key,0)+c
    out={}
    for (ga,de),c in res.items():
        if c: out[(ga,tuple(x-k-N0*y for x,y in zip(de,ga)))]=c
    return out
if __name__=="__main__":
    random.seed(1); R=lambda h,n=5,d=4:{tuple(random.randrange(d) for _ in range(h)):random.randint(-3,3) or 1 for _ in range(n)}
    for _ in range(100):
        f,g=R(4),R(4)
        for i in range(3):
            assert p(p(f,i,4),i,4)==p(f,i,4)
            assert mul(g,p(f,i,4))==add(p(mul(s(g,i),f),i,4),mul(mul(dd(g,i),m(4,i)),f))
            if i<2: assert p(p(p(f,i,4),i+1,4),i,4)==p(p(p(f,i+1,4),i,4),i+1,4)
        q=dict(((1 if t!=1 else 0,)+(0,)*0+k[1:],v) for t in [0] for k,v in f.items())
        e4={(1,1,1,1):1}
        for i in range(3): assert mul(e4,D(f,i,4))==p(mul({tuple(int(t!=i) for t in range(4)):1},f),i,4)
    print("operator identities ok")
    codes=set()
    for n in range(2,int(sys.argv[1])+1):
        for c in itertools.product(*[range(n-i) for i in range(n)]):
            c=list(c)
            while c and c[-1]==0: c.pop()
            if len(c)>1: codes.add(tuple(c))
    Nmax=int(sys.argv[2]); worst=0; mism=0
    for c in sorted(codes,key=lambda c:(len(c),sum(c),c)):
        P=predict(c); assert all(v>0 for v in P.values()),c
        l=sum(c); first=None
        for N in range(Nmax,0,-1):
            nc=tuple(N*x for x in c); G=groth_fast(nc)
            if N*sum(c)<=8 and N<=2:
                H=groth(nc); h=len(c); assert all(not any(k[h:]) for k in H) and {k[:h]:v for k,v in H.items()}==G
            X=expand(G); Y={}
            for (ga,de),v in P.items():
                t=tuple(N*x+y for x,y in zip(ga,de)); Y[t]=Y.get(t,0)+v; assert sum(de)>=0 and sum(ga)==l
            if X!=Y: break
            first=N
        if first is None: mism+=1
        worst=max(worst,first or 99); print(c,"terms",len(P),"valid from N =",first,flush=True)
        if c==(1,0,1): print("   ",P)
    print("codes",len(codes),"worst threshold",worst,"failures",mism)
