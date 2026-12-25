"""SAT checks of the lemmas and of the end of the proof, using only the surgeries of the write-up.
 K m r      : Lemma 4 (types) from the surgeries ins/two/SR   (variables: colours between P and C)
 D m m'     : domination lemma
 G r m1 m2..: whole statement: a regular colouring with this cover in which no surgery applies -> expect UNSAT"""
import sys, itertools
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
class M:
    def __init__(s,r,ms):
        s.P=list(range(2*r+1)) if r else []; n=len(s.P); s.Cs=[]
        for m in ms: s.Cs.append(list(range(n,n+2*m))); n+=2*m
        s.N=n; s.v={}
        for a,b in itertools.combinations(range(n),2): s.v[a,b]=s.v[b,a]=len(s.v)//2+1
        s.top=len(s.v)//2; s.S=Cadical153(); s.count=0
        for i in range(len(s.P)-1): s.S.add_clause([s.lit(i,i+1,i%2==0)])
        for C in s.Cs:
            for i in range(len(C)): s.S.add_clause([s.lit(C[i],C[(i+1)%len(C)],i%2==0)])
    def lit(s,a,b,red): return s.v[a,b] if red else -s.v[a,b]
    def forbid(s,E): s.count+=1; s.S.add_clause([-s.lit(*e) for e in E])
def part(C):
    k=len(C); rho={};beta={}
    for i in range(k):
        a,b=C[i],C[(i+1)%k]; d=rho if i%2==0 else beta; d[a]=b;d[b]=a
    return rho,beta,C[0::2],C[1::2]
def walk(st,f,g,k):
    r=[st]
    for i in range(k-1): r.append((f if i%2==0 else g)[r[-1]])
    return r
def arc(st,f,g,end):  # from st by f,g,.. ending at `end` after an even number of steps
    a=[st];t=0
    while a[-1]!=end or t%2: a.append((f if t%2==0 else g)[a[-1]]);t+=1
    return a
def ins(M,P,C):
    rho,beta,A,B=part(C)
    for j in range(len(P)-1):
        col=j%2==0; sk=rho if col else beta
        for u in C: M.forbid([(P[j],u,col),(sk[u],P[j+1],col)])
def two(M,P,C):
    rho,beta,A,B=part(C);k=len(C)
    for j in range(len(P)-3):
        col=j%2==0; sk,ot=(rho,beta) if col else (beta,rho)
        for u in C:
            W=walk(u,ot,sk,k)
            for e in range(2,k,2): M.forbid([(P[j],u,col),(W[e-1],P[j+1],col),(P[j+2],W[e],col),(W[-1],P[j+3],col)])
def SR(M,P,C):
    rho,beta,A,B=part(C)
    for K in (A,B):
        for u in K:
            for v in K: M.forbid([(P[0],u,False),(P[-2],beta[u],False),(P[1],v,True),(P[-1],rho[v],True)])
def cc(M,C1,C2):
    if len(C1)<len(C2): C1,C2=C2,C1
    r1,b1,_,_=part(C1);r2,b2,_,_=part(C2)
    for s1,s2,col in((r1,r2,True),(b1,b2,False)):
        for u in C1:
            for w in C2: M.forbid([(u,w,col),(s1[u],s2[w],col)])
    a,b=len(C1),len(C2)
    red1=lambda i:i%2==0
    for d in(1,-1):
        for i in range(a):
            for j in range(b):
                E=[];ok=True
                for l in range(b//2):
                    i0=(i-2*l)%a; j0=(j+d*2*l)%b; j1=(j0+d)%b
                    cl=red1(i0); e2=red1(j0 if d==1 else j1)
                    if cl==e2: ok=False;break
                    E+=[(C1[i0],C2[j0],cl),(C2[j1],C1[(i0+1)%a],cl)]
                if ok: M.forbid(E)
def chordpaths(C):
    """(chord u,v,colour), end1, end2 : Hamilton paths of C whose missing colour is that colour"""
    rho,beta,A,B=part(C)
    for sk,col in((beta,False),(rho,True)):
        for K in(A,B):
            for u,v in itertools.permutations(K,2): yield [(u,v,col)],sk[u],sk[v],col
def plain(C):
    rho,beta,A,B=part(C)
    for sk,col in((beta,False),(rho,True)):
        for u in C: yield [],u,sk[u],col
def final(M,P,Cs):
    for C in Cs:
        ins(M,P,C);two(M,P,C);SR(M,P,C)
        for E,a,b,col in itertools.chain(chordpaths(C),plain(C)):
            for j in range(0 if col else 1,len(P)-1,2): M.forbid(E+[(P[j],a,col),(b,P[j+1],col)])
            for i in range(1 if col else 2,len(P),2):
                for j in range(i+2,len(P),2): M.forbid(E+[(P[i-1],a,col),(b,P[j-1],col),(P[i],P[j],col)])
            # mirror image: .. p_i | p_j .. p_{i+1} | C | p_{j+1} ..  (p_i p_j has the colour that follows p_i)
            for i in range(0 if col else 1,len(P),2):
                for j in range(i+2,len(P)-1,2): M.forbid(E+[(P[i],P[j],col),(P[i+1],a,col),(b,P[j+1],col)])
    for C,D in itertools.permutations(Cs,2):
        if C[0]<D[0]: cc(M,C,D)
        for E,a,b,col in chordpaths(C):
            sk=part(D)[0 if col else 1]
            for w in D: M.forbid(E+[(b,w,col),(sk[w],a,col)])
        for j in range(len(P)-1):
            col=j%2==0; s1=part(C)[0 if col else 1]; s2=part(D)[0 if col else 1]
            for u in C:
                for w in D: M.forbid([(P[j],u,col),(s1[u],w,col),(s2[w],P[j+1],col)])
        # I+/I- surgery: w of D moved into C, and mirror image
        for PP,sw in((P,False),(P[::-1],True)):
            f=(lambda t:not t) if sw else (lambda t:t)
            r1,b1,A1,B1=part(C);r2,b2,_,_=part(D)
            if sw: r1,b1,r2,b2=b1,r1,b2,r2
            for K in(A1,B1):
                for w in D:
                    for u in K:
                        for v in K:
                            M.forbid([(PP[0],b2[w],f(False)),(r2[w],PP[1],f(True)),(PP[-2],u,f(False)),(v,w,f(True)),(w,b1[u],f(False)),(r1[v],PP[-1],f(True))])
kind=sys.argv[1]; a=list(map(int,sys.argv[2:]))
if kind=='K':
    m,r=a; X=M(r,[m]); P=X.P;C=X.Cs[0]; ins(X,P,C);two(X,P,C);SR(X,P,C); rho,beta,A,B=part(C); x,y=P[0],P[-1]
    # negation of the conclusion
    for K in(A,B): X.S.add_clause([X.lit(x,c,False) for c in K]); X.S.add_clause([X.lit(y,c,True) for c in K])
    X.S.add_clause([X.lit(P[1],c,True) for c in C]); X.S.add_clause([X.lit(P[-2],c,False) for c in C])
elif kind=='D':
    X=M(0,a); C,D=X.Cs; cc(X,C,D)
    for U,V in((C,D),(D,C)):
        _,_,A,B=part(U)
        for K,L in((A,B),(B,A)): X.S.add_clause([X.lit(u,v,False) for u in K for v in V]+[X.lit(u,v,True) for u in L for v in V])
else:
    X=M(a[0],a[1:]); final(X,X.P,X.Cs); n=(X.N-1)//2; top=X.top
    for u in range(X.N):
        c=CardEnc.equals([X.v[u,w] for w in range(X.N) if w!=u],bound=n,top_id=top,encoding=EncType.seqcounter); top=max(top,c.nv)
        for cl in c.clauses: X.S.add_clause(cl)
print(kind,a,"SAT  <-- PROBLEM" if X.S.solve() else "UNSAT (as proved)",flush=True)
