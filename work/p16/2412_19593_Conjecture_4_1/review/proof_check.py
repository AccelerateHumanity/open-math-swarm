"""Independent recheck for the PROOF review. Exact integers only.
1. W(G2) generated from its Cartan matrix, L_{3,2} for each element, with reduced words.
2. The tables ra, rb, ca, cb, da, db and the index formulas of solution.lean.
3. All k,h for a few more small types, W enumerated from the Cartan matrix."""
from collections import Counter
def cartan(t,n):
    # A[i][j] = <alpha_i, alpha_j^vee>
    A=[[2*(i==j) for j in range(n)] for i in range(n)]
    def e(i,j,x=-1,y=-1): A[i][j]=x; A[j][i]=y
    if t=='G': e(0,1,-1,-3)            # alpha_0 short, alpha_1 long
    elif t=='F': e(0,1); e(1,2,-2,-1); e(2,3)
    elif t=='D':
        for i in range(n-2): e(i,i+1)
        e(n-3,n-1)
    else:
        for i in range(n-1): e(i,i+1)
        if t=='B': e(n-2,n-1,-2,-1)    # last root short
        if t=='C': e(n-2,n-1,-1,-2)    # last root long
    return A
def system(A):
    n=len(A)
    def s(i,v):
        w=list(v); w[i]-=sum(v[j]*A[j][i] for j in range(n)); return tuple(w)
    S=[tuple(int(i==j) for j in range(n)) for i in range(n)]
    R=set(S); st=list(S)
    while st:
        v=st.pop()
        for i in range(n):
            u=s(i,v)
            if u not in R: R.add(u); st.append(u)
    R=sorted(R); ix={r:i for i,r in enumerate(R)}
    gens=[tuple(ix[s(i,r)] for r in R) for i in range(n)]
    e=tuple(range(len(R))); W={e:''}; lay=[e]
    while lay:
        nx=[]
        for w in lay:
            for i,g in enumerate(gens):
                u=tuple(w[x] for x in g)      # w * s_i
                if u not in W: W[u]=W[w]+'ab23456'[i]; nx.append(u)
        lay=nx
    return R,W
def uni(c):
    m=c.index(max(c)); return all(c[i]<=c[i+1] for i in range(m)) and all(c[i]>=c[i+1] for i in range(m,len(c)-1))
def scan(t,n):
    R,W=system(cartan(t,n)); ht=[sum(r) for r in R]
    pos=[i for i,h in enumerate(ht) if h>0]; H=max(ht); bad=[]
    masks=[]
    for w in W:                               # {a>0 : w a<0}; w runs over all inverses
        masks.append(sum(1<<p for p,i in enumerate(pos) if ht[w[i]]<0))
    for k in range(3,H+2):
        for h in range(1,k+1):
            m=sum(1<<p for p,i in enumerate(pos) if (ht[i]-h)%k==0)
            C=Counter((x&m).bit_count() for x in masks); c=[C[i] for i in range(max(C)+1)]
            if not uni(c): bad.append((k,h,c))
    print(t,n,'|Phi+|',len(pos),'|W|',len(W),'non-unimodal:',bad,flush=True)
R,W=system(cartan('G',2))
print('G2 roots',R,'order',len(W)); tot=Counter()
for w,word in W.items():
    inv=[R[w[i]] for i in range(12) if sum(R[w[i]])>0 and sum(R[i])<0]  # Phi+ cap w(Phi-)
    L=sum(sum(r)%3==2 for r in inv); tot[L]+=1
    print('%-7s L=%d'%(word or 'e',L),sorted(inv,key=lambda r:[(1,0),(3,1),(2,1),(3,2),(1,1),(0,1)].index(r)))
print('B_{3,2}:',sorted(tot.items())); assert tot=={0:5,1:2,2:5}
ra=[1,3,2,3,1,0,-1,-3,-2,-3,-1,0]; rb=[0,1,1,2,1,1,0,-1,-1,-2,-1,-1]
ca=[2,1,1,0,-1,-1,-2,-1,-1,0,1,1]; cb=[-3,-1,0,1,3,2,3,1,0,-1,-3,-2]
da=[1,1,2,1,1,0,-1,-1,-2,-1,-1,0]; db=[0,1,3,2,3,1,0,-1,-3,-2,-3,-1]
N=range(12); P=lambda i,j: ra[i]*ca[j]+rb[i]*cb[j]
assert sorted(zip(ra,rb))==R and len(set(zip(ca,cb)))==12
for i in N:
    assert P(i,i)==2 and ca[i]==da[i]*ca[0]+db[i]*ca[5] and cb[i]==da[i]*cb[0]+db[i]*cb[5]
    for j in N:
        r=(2*i+6-j)%12
        assert (ra[j]-P(j,i)*ra[i],rb[j]-P(j,i)*rb[i])==(ra[r],rb[r])
        assert (ca[j]-P(i,j)*ca[i],cb[j]-P(i,j)*cb[i])==(ca[r],cb[r])
E={(q,b):tuple((2*q+x if b else 2*q-x)%12 for x in N) for q in range(6) for b in (1,0)}
ix=[R.index(x) for x in zip(ra,rb)]; bk={v:i for i,v in enumerate(ix)}
assert set(E.values())=={tuple(bk[w[ix[x]]] for x in N) for w in W}, 'elt is not W'
val=lambda p: sum(ra[i]+rb[i]>0 and ra[p[i]]+rb[p[i]]<0 and (ra[i]+rb[i])%3==2 for i in N)
print('val rotations',[val(E[q,1]) for q in range(6)],'reflections',[val(E[q,0]) for q in range(6)])
for t,n in [('G',2),('A',3),('A',4),('A',5),('B',2),('B',3),('C',3),('B',4),('C',4),('D',4),('B',5),('C',5),('D',5),('F',4)]: scan(t,n)
