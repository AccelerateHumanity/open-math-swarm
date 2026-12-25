# 2605.30397 Conj 1.31 (LRS parabolic conjecture) brute force over F_2, n=4 (also n<=3 sanity), m<=3
import itertools,sys
import sympy as sp
t=sp.symbols('t'); q=2
def qtmult(N,gam):
    num=sp.prod([1-t**(q**N-q**k) for k in range(N)])
    den=1;C=0
    for g in gam:
        for j in range(C,C+g): den*=1-t**(q**(C+g)-q**j)
        C+=g
    return sp.Poly(sp.cancel(num/den),t)
def rhs(m,al):
    tot=sp.Poly(0,t)
    for be in itertools.product(*[range(a+1) for a in al]):
        if sum(be)>m: continue
        B=list(itertools.accumulate(be))
        e=sum((a-b)*(q**m-q**Bi) for a,b,Bi in zip(al,be,B))
        tot+=sp.Poly(t**e,t)*qtmult(m,list(be)+[m-sum(be)])
    return tot.all_coeffs()[::-1]
def lhs(m,n,gens):
    Q=1<<m; out=[]
    for d in range(n*(Q-1)+1):
        mons=[e for e in itertools.product(range(Q),repeat=n) if sum(e)==d]
        idx={e:i for i,e in enumerate(mons)}
        rows=[0]*len(mons)  # we build columns of (T-I)^T: for each monomial basis vector, its image bits over all gens
        # kernel of linear map v -> ((T_g - I)v)_g ; matrix columns = images of basis monomials
        cols=[]
        for e in mons:
            img=0;sh=0
            for (i,j) in gens:
                vec={}
                for k in range(e[i]+1):
                    if k & ~e[i]: continue
                    f=list(e); f[i]-=k; f[j]+=k
                    if f[j]>=Q: continue
                    f=tuple(f); vec[f]=vec.get(f,0)^1
                vec[e]=vec.get(e,0)^1
                for f,c in vec.items():
                    if c: img^=1<<(sh+idx[f])
                sh+=len(mons)
            cols.append(img)
        # rank of cols
        piv={};r=0
        for c in cols:
            while c:
                p=c.bit_length()-1
                if p in piv: c^=piv[p]
                else: piv[p]=c;r+=1;break
        out.append(len(mons)-r)
    while out and out[-1]==0: out.pop()
    return out
def comps(n):
    if n==0: yield (); return
    for a in range(1,n+1):
        for c in comps(n-a): yield (a,)+c
n=int(sys.argv[1]);M=int(sys.argv[2])
for m in range(int(sys.argv[3]) if len(sys.argv)>3 else 1,M+1):
    for al in comps(n):
        blocks=[];s=0
        for a in al: blocks.append(list(range(s,s+a))); s+=a
        res={}
        for conv in (0,1):
            gens=[]
            for bi,B in enumerate(blocks):
                for i in B:
                    for j in B:
                        if i!=j: gens.append((i,j))
                for bj,C in enumerate(blocks):
                    if bj>bi:
                        for i in B:
                            for j in C: gens.append((i,j) if conv==0 else (j,i))
            res[conv]=lhs(m,n,gens)
        R=[int(c) for c in rhs(m,al)]
        while R and R[-1]==0: R.pop()
        print(n,m,al,"conv0",res[0]==R,"conv1",res[1]==R, "" if (res[0]==R or res[1]==R) else ("<<<", R, res),flush=True)
