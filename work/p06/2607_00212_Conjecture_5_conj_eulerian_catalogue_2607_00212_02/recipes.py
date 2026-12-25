# Find, for each residue/order class, one uniform recipe (reversal, p, q, witnesses) valid on all sampled instances.
import itertools,sys
def P1(m,p,q,s):
    if m%3==2: return (s>p+1 and (s-p)%3==0) or (s<p and (s-p-1)%3==0)
    return (p+2<=s<=q and (s-p)%3==0) or (s<p and (s-p-1)%3==0) or (s>q and s!=p+1 and (s-p-2)%3==0)
def Q1(m,p,q,s):
    if m%3==2: return (s>q+1 and (s-q)%3==0) or (s<q and (s-q-1)%3==0)
    return (p<s<q and (s-q-1)%3==0) or (s>q+1 and (s-q)%3==0) or (s<=p and (s-q-2)%3==0)
def apply(inst,rev):
    # inst: dict name->(t0,t1)
    if rev is None: return dict(inst)
    s,t=inst[rev]
    f=lambda x: s+t-x if s<=x<=t else x
    return {k:tuple(sorted(map(f,v))) for k,v in inst.items()}
def cands(names):
    ed=[(n,i,o) for n in names for i in(0,1) for o in(0,-1)]
    for rev in [None]+list(names):
        for (e1,e2) in itertools.product(ed,ed):
            if e1!=e2: yield rev,e1,e2
def check(inst,m,r):
    rev,(n1,i1,o1),(n2,i2,o2)=r
    I=apply(inst,rev)
    p=(I[n1][i1]+o1)%m; q=(I[n2][i2]+o2)%m
    if not(0<=p<q<m): return False
    if (2*(q-p)-m)%3: return False
    return P1(m,p,q,I[n1][1-i1]) and Q1(m,p,q,I[n2][1-i2])
def solve(classes,names):
    cs=list(cands(names)); out={}
    for k,insts in sorted(classes.items()):
        ok=[r for r in cs if all(check(i,m,r) for i,m in insts)]
        out[k]=(len(insts),ok)
    return out
def order(*a): return ''.join(n for _,n in sorted(a))
M=26
if __name__=="__main__":
    print("m=2 mod 3, a,b,c")
    cl={}
    for m in (17,20,23):
        for A in range(3,m):
            for B in range(A+1,m):
                for C in range(A+1,m):
                    if B!=C: cl.setdefault((A%3,B%3,C%3,order((B,'B'),(C,'C'))),[]).append(({'a':(0,A),'b':(1,B),'c':(2,C)},m))
    for k,(n,ok) in solve(cl,'abc').items(): print(k,n,ok[:2])
    print("m=2 all residues 2 with d")
    cl={}
    for m in (20,23):
        for A in range(5,m,3):
            for B in range(A+3,m,3):
                for C in range(A+3,m,3):
                    for E in range(A+1,m):
                        if len({B,C,E})==3: cl.setdefault((E%3,order((B,'B'),(C,'C'),(E,'E'))),[]).append(({'a':(0,A),'b':(1,B),'c':(2,C),'d':(3,E)},m))
    for k,(n,ok) in solve(cl,'abcd').items(): print(k,n,ok[:2])
    print("m=1, A>=4, with d (x_3)")
    cl={}
    for m in (16,19):
        for A in range(4,m):
            for B in range(A+1,m):
                for C in range(A+1,m):
                    for E in range(A+1,m):
                        if len({B,C,E})==3: cl.setdefault((A%3,B%3,C%3,E%3,order((B,'B'),(C,'C'),(E,'E'))),[]).append(({'a':(0,A),'b':(1,B),'c':(2,C),'d':(3,E)},m))
    R=solve(cl,'abcd')
    print(len(R),"classes; without recipe:",[k for k,(n,ok) in R.items() if not ok])
    print("m=1, A>=4, a,b,c only: without recipe")
    cl={}
    for m in (16,19,22):
        for A in range(4,m):
            for B in range(A+1,m):
                for C in range(A+1,m):
                    if B!=C: cl.setdefault((A%3,B%3,C%3,order((B,'B'),(C,'C'))),[]).append(({'a':(0,A),'b':(1,B),'c':(2,C)},m))
    for k,(n,ok) in solve(cl,'abc').items(): print(k,n,ok[:2])
    print("m=1, A=3, with d at 4")
    cl={}
    for m in (16,19,22):
        for B in range(5,m):
            for C in range(5,m):
                for E in range(5,m):
                    if len({B,C,E})==3: cl.setdefault((B%3,C%3,E%3,order((B,'B'),(C,'C'),(E,'E'))),[]).append(({'a':(0,3),'b':(1,B),'c':(2,C),'d':(4,E)},m))
    R=solve(cl,'abcd')
    for k,(n,ok) in R.items(): print(k,n,ok[:1])
    # greedy cover
    for nm,ks in (("A=3",R),):
        S=set(ks); 
        while S:
            cnt={}
            for k in S:
                for r in ks[k][1]: cnt[r]=cnt.get(r,0)+1
            if not cnt: print("uncovered",S);break
            r=max(cnt,key=cnt.get); cov={k for k in S if r in ks[k][1]}; print(nm,r,sorted(cov)); S-=cov
