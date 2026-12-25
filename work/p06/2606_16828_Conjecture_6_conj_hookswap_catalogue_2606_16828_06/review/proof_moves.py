"""Checks the explicit moves of the proof (not the values): for every run-pair list with boundary length <= M,
the move named in the text exists and lands where the text says. Pairs are (multiplicity, drop)."""
import sys
M=int(sys.argv[1])
A=lambda x:x[0]==1 and x[1]%2==1
B=lambda x:x[1]==1 and x[0]%2==1
def parts(p):
    out=[];s=0
    for a,b in reversed(p): s+=b; out=[s]*a+out
    return tuple(out)
def options(l): return {l[:i]+l[i+1:] for i in range(len(l))}|{tuple(y for y in(x-(x>=j) for x in l) if y) for j in range(1,l[0]+1)}
def LR(p):
    k=len(p);L=R=0
    while L<k and A(p[L]):L+=1
    while R<k and B(p[k-1-R]):R+=1
    return L,R
def hook(p): return len(p)==2 and A(p[0]) and B(p[1])
def dual(p): return tuple((b,a) for a,b in reversed(p))
def st(p):
    L,R=LR(p);k=len(p);return min(k,L+R),L+R>=k
def genV(q):  # odd, generic, L+R even
    L,R=LR(q);K=q[L:len(q)-R]
    return sum(map(sum,q))%2==1 and L+R<len(q) and (len(K)>1 or min(K[0])>=2) and (L+R)%2==0
allB=lambda s:all(map(B,s))
def F1(q): return len(q)>=2 and q[0][0]==1 and q[0][1]%2==0 and q[1]==(1,1) and allB(q[2:]) and len(q)>=4 and len(q)%2==0
def F2(q): return q[0]==(2,1) and allB(q[1:]) and len(q)>=3 and len(q)%2==1
def lowlast(p,L):  # shorten the last prefix pair
    P,(o,b),K=p[:L-1],p[L-1],p[L:]
    return P+((1,b-1),)+K if b>1 else P+((K[0][0]+1,K[0][1]),)+K[1:]
def U(P,a,c,S): return P+((a,2),)+S if c==1 else P+((a,1),(c-1,1))+S
def Tmove(p):
    L,R=LR(p);k=len(p)
    if L+R<k: return lowlast(p,L) if L else dual(lowlast(dual(p),R))
    s=k-R; P=p[:s]; S=p[s:]     # longest all-B suffix: P does not end in (1,1)
    if len(P)>=2:
        Q=P[:-2];c=P[-2][1];b=P[-1][1]
        return Q+(((2,b),) if c==1 else ((1,c-1),(1,b)))+S
    if not P and S[0][0]>=3: return U((),S[0][0],S[1][0],S[2:])
    b,S=(P[0][1],S) if P else (1,S[1:])
    if S[0][0]>=3: return U(((1,b),),S[0][0],S[1][0],S[2:])
    return ((1,b-1),)+S if b>1 else ((2,1),)+S[1:]
def oddmoves(p):  # moves used for 'every odd list reaches both classes'
    L,R=LR(p);k=len(p);K=p[L:k-R]
    if K[-1][1]==1:                      # (a,1), a even
        i=k-R-1;a=K[-1][0];Q=p[:i];S=p[i+1:]
        return [Q+(((a+S[0][0],1),)+S[1:] if S else ()),Q+((a-1,1),)+S]
    if K[0][0]==1: return [dual(q) for q in oddmoves(dual(p))]
    if (L+R)%2: return [lowlast(p,L) if L else dual(lowlast(dual(p),R))]
    i=next(i for i in range(L,k-R) if sum(p[i])%2);a,b=p[i]
    if b==1: c,d=p[i+1];return [p[:i]+((a+c,d),)+p[i+2:]]
    if a==1: c,d=p[i-1];return [p[:i-1]+((c,d+b),)+p[i+1:]]
    return [p[:i]+(((a-1,b),) if a%2 else ((a,b-1),))+p[i+1:]]
def lists(m):
    if m==0: yield ();return
    for t in range(2,m+1):
        for q in lists(m-t):
            for a in range(1,t): yield ((a,t-a),)+q
n=[0,0,0]
for m in range(2,M+1):
    for p in lists(m):
        o=options(parts(p));L,R=LR(p);k=len(p);D,cov=st(p)
        if m%2:
            qs=oddmoves(p);z=set()
            for q in qs:
                assert parts(q) in o and sum(map(sum,q))%2==0,(p,q)
                d,c=st(q); 
                if d%2==0:z.add('Z')
                if (d%2==0)!=c:z.add('Q')
            assert z=={'Z','Q'},(p,qs);n[0]+=1
        else:
            for q in ([p[1:]] if A(p[0]) else [])+([p[:-1]] if B(p[-1]) else []):
                assert parts(q) in o and st(q)==(D-1,cov),(p,q);n[1]+=1
            if not hook(p) and ((k%2==0) if cov else D%2==1):
                q=Tmove(p);assert parts(q) in o and (genV(q) or F1(q) or F2(q)),(p,q);n[2]+=1
print("boundary length <=",M,": odd lists",n[0],"; parity-preserving moves",n[1],"; (T) moves",n[2],"; all as claimed")
