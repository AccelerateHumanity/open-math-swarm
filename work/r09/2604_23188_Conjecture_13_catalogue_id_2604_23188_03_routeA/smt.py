"""For words with exactly r runs (all run lengths, no bound), prove sq(w) >= F(A)+F(B)+c by integer linear arithmetic.
The counted families are described in writeup.md. Every count is a LOWER bound of the number of distinct abelian squares.
usage: smt.py r c [timeout_s]   |  smt.py test   (formulas against brute force)"""
import sys, itertools, random, time
from collections import defaultdict
class PyOps:
    @staticmethod
    def ite(c,a,b): return a if c else b
    AND=staticmethod(lambda *a: all(a)); div=staticmethod(lambda a,b:a//b)
def terms(x,O):
    """yield (i,j,c,count); count = number of (s,t) with s in 1..x_i, t in 1..x_j such that
    (last s letters of run i) runs i+1..j-1 (first t letters of run j) is an abelian square with centre in run c
    (u = number of letters of run c in the first half, 1<=u<=x_c)."""
    ite,AND,div=O.ite,O.AND,O.div; r=len(x)
    mx=lambda a,b: ite(a>=b,a,b); mn=lambda a,b: ite(a<=b,a,b)
    def par(lo,hi,q):   # integers v in [lo,hi] with v = q mod 2
        return mx(div(hi-q,2)-div(lo-q-1,2),0)
    for i in range(r):
        for j in range(i+2,r):
            for c in range(i+1,j):
                sg=lambda k: 1 if k<c else -1
                o=sum(sg(k)*x[k] for k in range(i+1,j) if (k-c)%2)          # other letter, interior, before-after
                p=sum(sg(k)*x[k] for k in range(i+1,j) if (k-c)%2==0 and k!=c)
                X=x[c]; iO=(i-c)%2==1; jO=(j-c)%2==1
                # need o_total=0 and X-p_total even, 2<=X-p_total<=2X
                if iO and jO:      # s + o = t
                    n=ite(AND(p<=X-2,p>=-X,div(X-p,2)*2==X-p), mx(mn(x[i],x[j]-o)-mx(1,1-o)+1,0),0)
                elif iO:           # s=-o ; p_total=p-t : t = X-p.. ; 2<=X-p+t<=2X
                    n=ite(AND(o<=-1,-o<=x[i]), par(mx(1,2-X+p),mn(x[j],X+p),X+p),0)
                elif jO:           # t=o ; p_total=p+s
                    n=ite(AND(o>=1,o<=x[j]), par(mx(1,-X-p),mn(x[i],X-p-2),X+p),0)
                else:              # o=0 ; p_total=p+s-t ; only the lines t=1 (all s) and s=1 (t>=2)
                    n1=par(mx(1,1-X-p),mn(x[i],X-p-1),X+p+1)
                    n2=par(mx(2,3-X+p),mn(x[j],X+p+1),X+p+1)
                    n=ite(o==0,n1+n2,0)
                yield i,j,c,n
def test():
    from lb import pairs, brute, F
    rnd=random.Random(1); worst=defaultdict(lambda:99)
    for it in range(30000):
        r=rnd.randint(3,8); x=[rnd.choice([1,1,2,3,rnd.randint(1,9),rnd.randint(1,15)]) for _ in range(r)]
        d=defaultdict(int)
        for i,j,c,n in terms(x,PyOps): d[i,j]+=n
        for (i,j),n in d.items():
            P=pairs(x,i,j); 
            if (j-i)%2==0 and any(True for s,t in P):
                # exact except in the two-parameter case, where only s=1 or t=1 is counted
                L=[(s,t) for s,t in P if s==1 or t==1]
                assert n in (len(P),) or len(L)<=n<=len(P),(x,i,j,n,len(P),len(L))
            else: assert n==len(P),(x,i,j,n,len(P))
        A,B=sum(x[::2]),sum(x[1::2])
        T=total(x,d); b,_=brute(x); assert T<=b,(x,T,b)
        if A>=4 and B>=4: worst[r]=min(worst[r],T-F(A)-F(B))
    print('formulas agree with brute force; worst certified excess by runs',dict(sorted(worst.items())))
def total(x,d):
    r=len(x); T=sum(max(x[a::2],default=0)//2 for a in (0,1))
    for l in range(3,r+1):
        for f in (0,1):
            cl=defaultdict(int)
            for i in range(f,r-l+1,2): k=tuple(x[i+1:i+l-1]); cl[k]=max(cl[k],d[i,i+l-1])
            T+=sum(cl.values())
    return T
def prove(r,c,tmo):
    import z3
    class Z:
        ite=staticmethod(lambda c,a,b:z3.If(c,a,b)); AND=staticmethod(lambda *a:z3.And(*[z3.BoolVal(q) if isinstance(q,bool) else q for q in a])); div=staticmethod(lambda a,b:a/b)
    x=[z3.Int('x%d'%i) for i in range(r)]; S=z3.SolverFor('QF_LIA'); S.set('timeout',int(tmo*1000))
    cons=[v>=1 for v in x]; d=defaultdict(list)
    class ZZ(Z):
        ite=staticmethod(lambda c,a,b: (a if c else b) if isinstance(c,bool) else z3.If(c,a,b))
    for i,j,cc,n in terms([v+0 for v in x],ZZ): d[i,j].append(n)
    N={}
    for (i,j),L in d.items():
        N[i,j]=z3.Int('n_%d_%d'%(i,j)); cons.append(N[i,j]==sum(L))
    A=sum(x[::2]);B=sum(x[1::2]); cons+=[A>=4,B>=4]; Ts=[]
    for a in (0,1):
        for k,run in enumerate([x[a::2]]):
            t=z3.Int('triv%d'%a); Ts.append(t)
            for v in run: cons.append(2*t>=v-1)
    for l in range(3,r+1):
        for f in (0,1):
            I=list(range(f,r-l+1,2))
            if not I: continue
            t=z3.Int('T_%d_%d'%(l,f)); Ts.append(t)
            for k in range(1,len(I)+1):
                for sub in itertools.combinations(I,k):
                    dist=[z3.Or([x[p+q]!=x[p2+q] for q in range(1,l-1)]) for p,p2 in itertools.combinations(sub,2)]
                    cons.append(z3.Implies(z3.And(dist) if dist else z3.BoolVal(True),t>=sum(N[p,p+l-1] for p in sub)))
    FA,FB=z3.Ints('FA FB'); cons+=[4*FA<=A+2,A+2<=4*FA+3,4*FB<=B+2,B+2<=4*FB+3]
    cons.append(sum(Ts)<=FA+FB+c-1)
    S.add(cons); t0=time.time()
    if len(sys.argv)>4:                      # cross-check with cvc5 on the exported SMT-LIB text
        import cvc5
        txt='(set-logic QF_LIA)\n'+S.to_smt2().replace('(set-info :status unknown)','')
        tm=cvc5.TermManager(); sl=cvc5.Solver(tm); sl.setOption('tlimit',str(int(tmo*1000))); p=cvc5.InputParser(sl)
        p.setStringInput(cvc5.InputLanguage.SMT_LIB_2_6,txt,'q'); sm=p.getSymbolManager()
        while True:
            cm=p.nextCommand()
            if cm.isNull(): break
            out=cm.invoke(sl,sm)
            if str(out).strip(): print('cvc5 r=%d c=%d'%(r,c),str(out).strip(),'%.1fs'%(time.time()-t0),flush=True)
        return; res=S.check(); print('r=%d c=%d'%(r,c),res,'%.1fs'%(time.time()-t0),flush=True)
    if res==z3.sat: m=S.model(); print('  not certified:',[m[v] for v in x])
if __name__=='__main__':
    if sys.argv[1]=='test': test()
    else: prove(int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]) if len(sys.argv)>3 else 600)
