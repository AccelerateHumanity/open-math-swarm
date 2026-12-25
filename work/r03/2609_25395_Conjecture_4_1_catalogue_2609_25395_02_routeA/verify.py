"""Independent check of the counterexample in W=<a,b,c | a^2,b^2,c^2,(ac)^2> = (C2xC2)*C2, plus the coefficient-1 fact."""
from itertools import product
def nf(w):   # shortlex normal form in the right-angled group: between b's keep the parity of a and of c
    st=[[0,0]]            # syllables separated by b
    for x in w:
        if x=='b':
            if len(st)>1 and st[-1]==[0,0]: st.pop()
            else: st.append([0,0])
        else: st[-1]['ac'.index(x)]^=1
    return 'b'.join('a'*p+'c'*q for p,q in st)
conj=lambda g,x: g+x+g[::-1]
d='ac'; g=d+'b'+d+'b'
path=['c','a',conj(d,'b'),conj(g,'c'),conj(g,'a')]
w='';ls=[0]
for t in path: w=nf(w+t); ls.append(len(w))
print(ls,w); assert ls==[0,1,2,3,10,11] and w==nf(conj(d+'b'+d,'b'))
def s(x,v):
    X,Y,Z=v
    return {'a':(-X+2*Y,Y,Z),'b':(X,-Y+2*X+2*Z,Z),'c':(X,Y,-Z+2*Y)}[x]
def act(w,v):
    for x in reversed(w): v=s(x,v)
    return v
e={'a':(1,0,0),'b':(0,1,0),'c':(0,0,1)}
A=[e['c'],e['a'],act(d,e['b']),act(g,e['c']),act(g,e['a'])]; beta=act(d+'b'+d,e['b']); print(A,beta)
assert beta not in A
# brute-force: every root of depth <=14 in a cone spanned by two members of A is one of the two
R=set(e.values()); fr=set(R)
for _ in range(14):
    fr={s(x,v) for v in fr for x in 'abc'}-R; fr={v for v in fr if min(v)>=0}; R|=fr
def cone(x,y,z):
    for i,j in ((0,1),(0,2),(1,2)):
        D=x[i]*y[j]-x[j]*y[i]
        if D:
            p=z[i]*y[j]-z[j]*y[i]; q=x[i]*z[j]-x[j]*z[i]
            return p*D>=0 and q*D>=0 and all(p*a+q*b==D*c for a,b,c in zip(x,y,z))
assert all(z in (x,y) for x in A for y in A if x!=y for z in R if cone(x,y,z)); print("closed among",len(R),"roots")
# finite simply-laced: roots without a coefficient 1
def pos(n,E):
    N=[[] for _ in range(n)]
    for i,j in E: N[i].append(j);N[j].append(i)
    S={tuple(int(i==j) for j in range(n)) for i in range(n)}; st=list(S)
    while st:
        v=st.pop()
        for i in range(n):
            u=list(v);u[i]=-v[i]+sum(v[j] for j in N[i]);u=tuple(u)
            if min(u)>=0 and u not in S: S.add(u);st.append(u)
    return S
for n in (6,7,8):
    S=pos(n,[(i,i+1) for i in range(n-2)]+[(2,n-1)]); print('E%d'%n,len(S),[v for v in S if 1 not in v])
for n in range(4,10):
    S=pos(n,[(i,i+1) for i in range(n-2)]+[(n-3,n-1)]); assert len(S)==n*(n-1) and all(1 in v for v in S)
