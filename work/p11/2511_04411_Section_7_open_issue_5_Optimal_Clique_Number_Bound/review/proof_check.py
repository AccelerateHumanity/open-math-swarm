"""Independent recheck of the finite steps of solution.lean (own code, does not import the author's scripts).
Reads only the certificate word lists from the Lean file, and also checks every fact without them."""
import re, itertools, math, os
from collections import Counter
def mul(a,b): return tuple(a[i] for i in b)           # (ab)(x)=a(b(x))
def inv(a):
    r=[0]*len(a)
    for i,x in enumerate(a): r[x]=i
    return tuple(r)
def gen(gs):
    e=tuple(range(len(next(iter(gs))))); S={e}; st=[e]
    while st:
        x=st.pop()
        for g in gs:
            y=mul(x,g)
            if y not in S: S.add(y); st.append(y)
    return frozenset(S)
def order(a):
    e=tuple(range(len(a))); k=1; y=a
    while y!=e: y=mul(y,a); k+=1
    return k
def ev(gs,w,n):
    r=tuple(range(n))
    for i in w: r=mul(r,gs[i]) if i<len(gs) else r
    return r
src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','solution.lean')).read()
def data(nm):
    m=re.search(r'^def '+nm+r' : [^\n]*? := (.*?)(?=\n\n|\n/--)',src,re.S|re.M); return eval(m.group(1))
a5,t5,b5=(1,2,0,3,4),(1,0,2,3,4),(1,2,3,4,0)
c7,s7,s7p,m7=(1,2,3,4,5,6,0),(0,2,1,6,4,5,3),(0,1,4,6,2,5,3),(0,3,6,2,5,1,4)
# ---- 1. arithmetic: every A dividing 15!/2, every admissible choice of n_p
F=math.factorial; top=F(15)//2; ex={2:10,3:6,5:3,7:2,11:1,13:1}
survivors={}
for es in itertools.product(*[range(v+1) for v in ex.values()]):
    A=math.prod(p**k for p,k in zip(ex,es))
    if A==1 or top%A: continue
    ch={p:[n for n in range(2,16) if n%p==1 and A%n==0 and F(n)%(2*A)==0] for p,k in zip(ex,es) if k}
    if all(ch.values()): survivors[A]=ch
print('A surviving the arithmetic:',survivors)
for A,ch in survivors.items():
    if A%7==0: assert A%5 and ch[7]==[8] and A%56==0 and all(x in(7,9) for x in ch[2]) and (ch[2]==[7] or ch[3]==[7] or 9 not in ch[2])
    else: assert A%5==0 and ch[5]==[6] and ch[3]==[10] and set(ch[2])<={5,9,15}
# ---- 2. the three 16-cliques of the Lean file
for nm,gs,n,N,D in (('A5',[a5,b5],5,60,[4]*5+[6]*10+[5]),('S5',[t5,b5],5,120,[8]*5+[6]*10+[5]),('L7',[c7,s7],7,168,[7]*8+[12]*8)):
    G=gen(gs); assert len(G)==N
    H=[gen([ev(gs,p[0],n),ev(gs,p[1],n)]) for p in data(nm+'X')]
    assert len(H)==16==len(set(H)) and [len(h) for h in H]==D
    for i in range(16):
        for j in range(i):
            assert gen(list(H[i])+list(H[j]))==G and len({mul(x,y) for x in H[i] for y in H[j]})<N
    print(nm,'clique of 16 verified; (order, element orders, orbit sizes):')
    for k,v in Counter((len(h),tuple(sorted(Counter(map(order,h)).items())),tuple(sorted(len({x[p] for x in h}) for p in range(n)))) for h in H).items(): print('   ',v,'x',k)
# ---- 3. degree seven checks
L=gen([c7,s7]); assert len(L)==168 and order(mul(c7,s7))==3
assert mul(mul(m7,s7),inv(m7))==s7p
assert mul(mul(m7,c7),inv(m7))==ev([c7],[0]*3,7)
mult={tuple(k*x%7 for x in range(7)) for k in range(1,7)}
W1,T,W2=data('chk1W'),data('T24'),data('chk2W'); cnt=Counter()
Tset={ev([c7,s7],w,7) for w in T}; assert Tset=={x for x in L if x[0]==0} and len(Tset)==24
for l in itertools.permutations(range(1,7)):
    t=(0,)+l
    if t not in mult:
        assert any((lambda x: order(x)==5 or x in(s7,s7p))(ev([c7,t],w,7)) for w in W1)
        K=gen([c7,t]); cnt['chk1',len(K)]+=1       # without words
        assert len(K)%5==0 or s7 in K or s7p in K
    g=[c7,s7,mul(mul(t,c7),inv(t)),mul(mul(t,s7),inv(t))]
    if t not in Tset:
        assert any(order(ev(g,w,7))==5 for w in W2)
        K=gen(g); assert len(K)%5==0; cnt['chk2',len(K)]+=1
print(dict(cnt))
# L simple: no union of classes gives a proper normal subgroup
def simple(G):
    return all(gen([mul(mul(g,x),inv(g)) for g in G])==G for x in G if order(x)>1)
print('L simple',simple(L),' A5 simple',simple(gen([a5,b5])))
