import itertools as I,numpy as np,clarabel,scipy.sparse as sp,sys
T=list(I.combinations(range(5),3));ix={t:a for a,t in enumerate(T)}
perms=list(I.permutations(range(5)))
G=[]
for m in range(1024):
    e=lambda t:(m>>ix[tuple(sorted(t))])&1
    if any(all(e(t) for t in I.combinations(q,3)) for q in I.combinations(range(5),4)): continue
    G.append(m)
seen=set();R=[]
for m in G:
    if m in seen: continue
    R.append(m)
    for p in perms: seen.add(sum(1<<ix[tuple(sorted(p[v] for v in t))] for a,t in enumerate(T) if m>>a&1))
print(len(G),len(R))
def moments(funcs,m,kind):
    """avg over perms of outer product"""
    e=lambda *t:(m>>ix[tuple(sorted(t))])&1
    k=len(funcs(0,0,0,0) if kind==3 else funcs(0)); M=np.zeros((k,k))
    for p in perms:
        if kind==3:
            x,y,z,w,u=p; s=e(x,y,z); a=funcs(s,e(x,y,w),e(x,z,w),e(y,z,w)); b=funcs(s,e(x,y,u),e(x,z,u),e(y,z,u))
        else: v,a1,a2,b1,b2=p; a=funcs(e(v,a1,a2)); b=funcs(e(v,b1,b2))
        M+=np.outer(a,b)
    M/=len(perms); return (M+M.T)/2
ind=lambda s,S:[s*(S==k) for k in range(4)]
F={
 'v':(1,lambda f:[1,f]),
 's1triv':(3,lambda s,p,q,r:[s,s*(p+q+r==1),s*(p+q+r==2)]),
 's1lin':(3,lambda s,p,q,r:[s,s*(p+q+r)]),
 's0triv':(3,lambda s,p,q,r:[(1-s)*(p+q+r==k) for k in range(4)]),
 's0lin':(3,lambda s,p,q,r:[(1-s),(1-s)*(p+q+r)]),
 's1std':(3,lambda s,p,q,r:[s*(p-q),s*r*(p-q)]),
 's0std':(3,lambda s,p,q,r:[(1-s)*(p-q),(1-s)*r*(p-q)]),
 'pair':(3,lambda s,p,q,r:[1,p]),
}
def solve(names,show=False):
    d=np.array([1-bin(m).count('1')/10 for m in R]); B=[[moments(F[n][1],m,F[n][0]) for m in R] for n in names]
    ks=[b[0].shape[0] for b in B]; nv=1+sum(k*(k+1)//2 for k in ks)
    # vars: lam, svec Q ; max lam; d - lam - <Q,M> >=0
    rows=[]
    for h in range(len(R)):
        r=[1.]
        for b,k in zip(B,ks):
            for j in range(k):
                for i in range(j+1): r.append(b[h][i,j]*(1 if i==j else 2**.5))
        rows.append(r)
    A=np.vstack([np.array(rows)]+[np.hstack([np.zeros((nv-1,1)),-np.eye(nv-1)])]); bb=np.concatenate([d,np.zeros(nv-1)])
    c=np.zeros(nv);c[0]=-1; st=clarabel.DefaultSettings();st.verbose=False
    s=clarabel.DefaultSolver(sp.csc_matrix((nv,nv)),c,sp.csc_matrix(A),bb,[clarabel.NonnegativeConeT(len(R))]+[clarabel.PSDTriangleConeT(k) for k in ks],st).solve()
    x=np.array(s.x); print(names,round(x[0],6),s.status)
    if show:
        o=1
        for n,k in zip(names,ks):
            Q=np.zeros((k,k))
            for j in range(k):
                for i in range(j+1): Q[i,j]=Q[j,i]=x[o]*(1 if i==j else 2**-.5);o+=1
            print(n,np.round(Q,5).tolist())
    return x[0]
if __name__=="__main__":
    solve(list(F))
    for r in (1,2,3):
        for c in I.combinations(F,r): solve(list(c))
