import time,sys
sys.argv=['x','300','1']
exec(open('lemma4.py').read())
t=time.time(); print(check(8,60,2,2,7000), time.time()-t)
t=time.time(); print("should fail with big mult", check(8,60,2,6,7000), time.time()-t)
# direct evaluation of T_s, independent slow
def series(parts,sh,M):
    x=[0]*M
    if sh<M: x[sh]=1
    for i in parts:
        for d in range(i,M): x[d]+=x[d-i]
    return x
def T(k,s,sh,M): return series(list(range(1,s+1))+list(range(1,k-s+1)),sh,M)
M=700
for k in (4,5,8,9,13,20,30,45):
    for s in (4,8,12):
        if s>k: continue
        a=T(k,s-2,(s-2)*s//2,M); b=T(k,s+2,(s+2)*(s+4)//2,M) if s+2<=k else [0]*M
        L=[u-v for u,v in zip(T(k,s,s*(s+1)//2+s//4,M),T(k,s,s*(s+2)//2,M))]
        assert all(2*l<=u+v for l,u,v in zip(L,a,b)),(k,s)
    for s in range(6,min(k,16)+1,2):
        a=T(k,s-2,(s-2)*s//2,M); b=T(k,s+2,(s+2)*(s+4)//2,M) if s+2<=k else [0]*M
        L=[u-v for u,v in zip(T(k,s,s*(s+1)//2+1,M),T(k,s,s*(s+2)//2,M))]
        assert all(l<=u+v for l,u,v in zip(L,a,b)),(k,s)
print("independent ok")
