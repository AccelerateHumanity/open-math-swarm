"""Numerical check of every step of writeup.md (small n)."""
import itertools,sys
from core import *
from step import violating
NM=int(sys.argv[1]) if len(sys.argv)>1 else 5
sgn=lambda k,a: '0' if abs(a)>k else '+-'[a<0]
def lt(n,a,b): return key(n,a)<key(n,b)
def between(n,x,c,y): return key(n,x)<key(n,c)<key(n,y)
def kind(n,v,w):
    d=[i for i in range(n) if v[i]!=w[i]]
    if len(d)==1: return 'F',d[0],d[0]
    p,q=d; return ('T' if v[p]==w[q] else 'N'),p,q
# 1. covers and violation lists; 3. shifts
for n in range(2,NM+1):
    M=Model(n); cov=0
    for v in M.elts:
        U=set(M.up[v]); pred=set()
        for p in range(n):
            if v[p]>0 and all(abs(c)<v[p] for c in v[p+1:]): pred.add(v[:p]+(-v[p],)+v[p+1:])
            for q in range(p+1,n):
                x,y=v[p],v[q]; u=v[p+1:q]; z=v[q+1:]
                if lt(n,x,y) and not any(between(n,x,c,y) for c in u): pred.add(v[:p]+(y,)+u+(x,)+z)
                if (x>0)!=(y>0) and lt(n,x,-y) and not any(between(n,x,c,-y) for c in u) and not any(between(n,x,c,-y) or between(n,x,-c,-y) for c in z): pred.add(v[:p]+(-y,)+u+(-x,)+z)
        assert pred==U,(n,v,pred-U,U-pred)
        for w in U:
            t,p,q=kind(n,v,w)
            for k in range(1,n+1):
                S=lambda c:sgn(k,c); x,y=v[p],v[q]; u=v[p+1:q]; z=v[q+1:]
                if t=='T':
                    a,b=S(x),S(y)
                    off={'+0':'+0','0-':'0-','+-':'+-'}.get(a+b,''); pv=any(S(c) in off for c in u)
                elif t=='F': pv= S(x)=='+' and any(S(c)!='0' for c in v[:p]+v[p+1:] if 1) and any(S(c)!='0' for c in v[p+1:])
                else:
                    pv=((S(x)=='0')!=(S(y)=='0'))
                assert pv==violating(n,k,v,w),(n,k,v,w,t)
            if n>=3 and p==0 and t!='T':
                # shift: s = s_1 unless N(1,2) with then s_2
                i=0 if not(t=='N' and q==1) else 1
                sw=lambda a:a[:i]+(a[i+1],a[i])+a[i+2:]
                vs,ws=sw(v),sw(w); dv=M.len[vs]-M.len[v]; dw=M.len[ws]-M.len[w]
                assert dv==dw
                if dv==1: c=set(M.up[vs])&set(M.up[w]); assert c=={ws}
                else: c=set(M.dn[ws])&set(M.dn[v]); assert c=={vs}
                for k in range(1,n+1):
                    if n>=4 and violating(n,k,v,w): assert violating(n,k,vs,ws),(v,w,k)
    print('covers, violation lists, shifts ok n=',n,flush=True)
# 2. root of every middle order
for n in range(3,NM+1):
    M=Model(n); sols=M.enum(); cnt=[0]*(n+1)
    viol={k:{e for e in M.var if violating(n,k,*e)} for k in range(1,n+1)}
    for E in sols:
        r=[k for k in viol if not(E&viol[k])]; assert len(r)==1; cnt[r[0]]+=1
    print('B',n,'middle orders',len(sols),'by root k=1..n',cnt[1:],flush=True)
# 4. cluster lemma
def trees(i,j):
    if j-i==1: yield frozenset([frozenset([i])]); return
    for c in range(i+1,j):
        for a in trees(i,c):
            for b in trees(c,j): yield a|b|{frozenset(range(i,j))}
def nonviol(T,Y,cl):
    """all jumps allowed by T are nonviolating for colouring cl: leaf->'+0-' """
    for x in Y:
        for y in Y:
            if x<y and cl[x]!=cl[y]:
                l=min((C for C in T if x in C and y in C),key=len); off=cl[x]+cl[y]
                if any(cl[c] in off and c not in l for c in Y): return False
    return True
for n in range(1,8):
    bad=0
    for T in trees(0,n):
        for i in range(n+1):
            for j in range(i,n+1):
                cl={a:'+' if a<i else '0' if a<j else '-' for a in range(n)}
                blocks=[frozenset(a for a in range(n) if cl[a]==c) for c in '+0-']
                isc=all(B in T for B in blocks if B)
                assert isc==nonviol(T,range(n),cl)
                loc=all(nonviol({C-{x} for C in T}-{frozenset()},[a for a in range(n) if a!=x],cl) for x in range(n))
                if loc and not isc: bad+=1; assert n<=3
    print('cluster lemma n=',n,'exceptions',bad,flush=True)
# 5. quotients: models and sorting orders
def word(k,v): return ''.join(sgn(k,a) for a in v)
def act(w,i,n):
    f=dict(zip('+0-','+0-'))
    if i<n: return w[:i-1]+w[i]+w[i-1]+w[i+1:]
    return w[:-1]+{'+':'-','-':'+','0':'0'}[w[-1]]
def wl(w,i,n): # is right mult by s_i a weak up step
    o='+0-'
    return o.index(w[i-1])<o.index(w[i]) if i<n else w[-1]=='+'
def gA(w,k):
    n=len(w); m=n-k; q=[p+1 for p in range(n) if w[p]=='-']; s=w.replace('-',''); P=[p+1 for p in reversed(range(len(s))) if s[p]=='+']; r=len(q)
    return tuple(m+1+n-q[i-1] if i<=r else P[i-r-1]-(k-i+1) for i in range(1,k+1))
def hB(w,k):
    n=len(w); m=n-k; neg=w.translate(str.maketrans('+-','-+')); g=gA(neg,k)
    return tuple(2*m+t-g[k-t] for t in range(1,k+1))
def words(n,k):
    v0=[word(k,v) for v in quotient(n,k)]; assert len(set(v0))==len(v0); return v0
def sortset(om,w,n,k):
    # lexicographically first reduced subword: greedy on full signed permutations
    u=w; out=[]
    def left(u,i): # s_i u: acts on values
        if i<n: 
            f={i:i+1,i+1:i,-i:-i-1,-i-1:-i}; return tuple(f.get(a,a) for a in u)
        return tuple(-a if abs(a)==n else a for a in u)
    for pos,i in enumerate(om):
        x=left(u,i)
        if length(n,x)<length(n,u): out.append(pos); u=x
    assert u==tuple(range(1,n+1)); return frozenset(out)
for n in range(2,NM+3):
    for k in range(1,n+1):
        m=n-k; Q=quotient(n,k); M=Model(n,Q); W={v:word(k,v) for v in Q}
        pi=[a for i in range(1,k+1) for a in list(range(k,n))+list(range(n,i-1,-1))]
        om=[a for j in range(1,m+1) for a in range(k+j-1,j-1,-1)]+[a for i in range(1,k+1) for a in range(n,i-1,-1)]
        assert len(pi)==len(om)==max(M.len.values())
        for (nm,f,omg,kindch) in (('A',gA,om,'0'),('B',hB,pi,'0')):
            F={v:f(W[v],k) for v in Q}; assert len(set(F.values()))==len(Q); 
            assert all(sum(F[v])==M.len[v] for v in Q)
            vals=set(F.values())
            if len(Q)<400: assert all(tuple(map(min,a,b)) in vals and tuple(map(max,a,b)) in vals for a in vals for b in vals)
            inv={x:v for v,x in F.items()}
            ED=set()
            for v in Q:
                for i in range(k):
                    x=F[v]; y=x[:i]+(x[i]+1,)+x[i+1:]
                    if y in inv: ED.add((v,inv[y]))
            assert all(e in M.var for e in ED); assert all(e in ED for e in M.var if is_weak(n,*e))
            strict={(W[v],W[w]) for v,w in ED if not is_weak(n,v,w)}
            allA={(W[v],W[w]) for v,w in M.var if not is_weak(n,v,w) and (lambda a,b:next((a[i],b[i]) for i in range(n) if a[i]!=b[i])==(('+','0') if nm=='A' else ('0','-')))(W[v],W[w])}
            assert strict==allA
            # sorting order = componentwise order: same covers/inclusions
            So={v:sortset(omg,v,n,k) for v in Q}
            if len(Q)<700:
                for a in Q:
                    for b in Q: assert (So[a]<=So[b])==all(p<=q for p,q in zip(F[a],F[b]))
    print('quotient models A=(ii), B=(i) ok n=',n,flush=True)
