import trans2,json
from trans2 import *
trans2.MS[:]=[0,1,20]
P={28:[(5,0),(6,1),(6,0)],30:[(10,0),(8,1),(8,0)]}
def full(n0,p,arr,cap,m):
    n=n0+4*m
    T=dict(lift(n0,m,p,p+n0//2,r,c) for r,c in cap)
    T.update(bulk(n0,0,0,m,p,arr)); return [T[r] for r in range(n)]
def istrans(n0,m,T):
    n=n0+4*m
    return len(T)==n and all(0<=c<n for c in T) and len(set(T))==n and len({(r+c+delta(n0,m,r,c))%n for r,c in enumerate(T)})==n
if __name__=='__main__':
    out={}
    for n0 in(28,30):
        Ts=[]
        for miss,(p,a) in enumerate(P[n0]):
            for seed in range(50):
                av=set(Ts[0][2])&set(Ts[1][2]) if miss==2 else set()
                r=solve(n0,0,0,p,a,miss,60,avoid=av,seed=seed)
                if isinstance(r,list): break
            print(n0,miss,p,a,r);assert isinstance(r,list);Ts.append((p,a,r))
        for m in range(150):
            assert check(n0,m)
            F=[full(n0,*t,m) for t in Ts]
            assert all(istrans(n0,m,T) for T in F),m
            com=[r for r in range(n0+4*m) if F[0][r]==F[1][r]==F[2][r]]
            assert not com,(m,com)
        out[n0]=Ts;print(n0,'verified m<150; specials',specials(n0))
    json.dump(out,open('final.json','w'))
