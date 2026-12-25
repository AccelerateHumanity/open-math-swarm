# Exact check over Z[u]/(u^4-u^2+1), u = i*omega (a primitive 12th root of unity).
# Finds the gauge F, checks Lemma 1 of the write-up, then tests the theorem on random closed walks.
import random
def mul(a,b):
    r=[0]*7
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]+=x*y
    for k in (6,5,4):
        c=r[k]; r[k]=0; r[k-2]+=c; r[k-4]-=c
    return tuple(r[:4])
add=lambda a,b:tuple(x+y for x,y in zip(a,b)); neg=lambda a:tuple(-x for x in a)
O=(0,0,0,0);I1=(1,0,0,0);u=(0,1,0,0);ui=(0,1,0,-1);t=add(ui,neg(u))
def mm(A,B): return tuple(add(mul(A[2*i],B[j]),mul(A[2*i+1],B[2+j])) for i in(0,1) for j in(0,1))
inv=lambda A:(A[3],neg(A[1]),neg(A[2]),A[0]); mneg=lambda A:tuple(map(neg,A))
al=(u,O,O,ui); be=(u,t,O,ui); ga=(ui,O,t,u); E=(I1,O,O,I1)
D={(1,0):inv(ga),(0,1):al,(-1,1):be,(-1,0):ga,(0,-1):inv(al),(1,-1):inv(be)}
def same(A,B): return A==B or A==mneg(B)
uc=lambda p:(1,2,3)[p%3]           # u_p in V4 (xor)
S=lambda a:{2:0,0:1,1:3}[a%3]      # S(a)-S(a-1)=u_a, S(-1)=0
assert all(S(a)^S(a-1)==uc(a) for a in range(3))
def c(v,d): # cochain
    if d==(-1,1): return S(v[0]-1)
    if d==(1,-1): return S(v[0])
    return 0
def nb(v): return [(1,0),(-1,1),(0,-1)] if (v[0]-v[1])%3==1 else [(0,1),(-1,0),(1,-1)]
# units from hexagon loops at v0=(1,0)
v0=(1,0); H=[(0,1),(-1,1),(-1,0),(0,-1),(1,-1),(1,0)]
def hexloop(k):
    P=E
    for j in range(6): P=mm(D[H[(k+j)%6]],P)
    return P
U={0:E}
# hexagon (0,0): first dir 120 (index1); (1,1): v0=c-(0,1), first dir 0 (index5); (2,-1): v0=c+(-1,1), dir 240 (index3)
U[uc(0)]=hexloop(1);U[uc(1)]=hexloop(5);U[uc(2)]=hexloop(3)
print("units",U)
if __name__=="__main__":
    F={v0:E};st=[v0];R=9
    while st:
        v=st.pop()
        for d in nb(v):
            w=(v[0]+d[0],v[1]+d[1])
            if max(map(abs,w))>R: continue
            G=mm(mm(D[d],F[v]),inv(U[c(v,d)]))
            if w in F: assert same(G,F[w]),(v,d)
            else: F[w]=G;st.append(w)
    print("gauge consistent on",len(F))
    per={}
    ok=True
    for px in range(1,13):
        for py in range(0,13):
            if all((v[0]+px,v[1]+py) not in F or same(F[v],F[v[0]+px,v[1]+py]) for v in F): print("period",px,py)
    for v,f in F.items():
        k=(v[0]%3,v[1]%3)
        if k in per: ok&=same(per[k],f)
        else: per[k]=f
    print("period 3:",ok)
    for k in sorted(per): print(k,per[k])
    # random closed walks: trace/±I versus parity of colour counts of the odd-crossing set
    def test(L):
        v=v0;P=E;cr=[]
        for d in L:
            P=mm(D[d],P)
            if d==(-1,1):cr.append((v[0]-1,v[1]))
            if d==(1,-1):cr.append((v[0],v[1]-1))
            v=(v[0]+d[0],v[1]+d[1])
        assert v==v0
        s={}
        for a,b in cr:
            for p in range(-60,a+1): s[(p,b-a+p)]=s.get((p,b-a+p),0)+1
        n=[0]*3
        for (p,q),m in s.items():
            if m%2: 
                assert p>-59; n[p%3]+=1
        eq=len({x%2 for x in n})==1
        assert eq==same(P,E)
        if not eq: assert add(P[0],P[3])==O
        return eq
    cnt=[0,0]
    for _ in range(4000):
        v=v0;L=[]
        for i in range(random.randrange(4,40)):
            d=random.choice(nb(v));L.append(d);v=(v[0]+d[0],v[1]+d[1])
        # return greedily
        from collections import deque
        Q=deque([v]);pr={v:None}
        while v0 not in pr:
            x=Q.popleft()
            for d in nb(x):
                y=(x[0]+d[0],x[1]+d[1])
                if y not in pr: pr[y]=(x,d);Q.append(y)
        back=[];x=v0
        while pr[x]: x,d=pr[x];back.append(d)
        cnt[test(L+back[::-1])]+=1
    print("random closed walks ok",cnt)
    # the bone counterexample
    P=E;v=v0
    bone=[(0,1),(-1,1)]*3+[(-1,0)]+[(0,-1),(1,-1)]*3+[(1,0)]
    for d in bone:P=mm(D[d],P)
    print("bone monodromy = I:",P==E)
    st2=[(0,1),(-1,1)]*2+[(-1,0),(0,-1)]*2+[(1,-1),(1,0)]*2
    P=E
    for d in st2:P=mm(D[d],P)
    print("stone monodromy = -I:",P==mneg(E))
