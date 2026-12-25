# explore structure of o1,o2 AvA and zero-sum for S={a,b}, a<b
import sys
def run(a,b,N):
    o1=[0]*N;o2=[0]*N;z=[0]*N;mv=['.']*N
    for h in range(a,N):
        c=[(s+o2[h-s],-o1[h-s],s) for s in (a,b) if s<=h]
        m=max(c); o1[h]=m[0];o2[h]=-m[1]
        opt=[x for x in c if x[:2]==m[:2]]
        t=[x for x in c if x[0]==m[0]]
        mv[h]='=' if len(opt)==2 else ('T' if len(t)==2 else '')+('a' if m[2]==a else 'b')
        z[h]=max(s-z[h-s] for s in (a,b) if s<=h)
        assert z[h]==o1[h]-o2[h],(a,b,h)
    return o1,o2,z,mv
if __name__=="__main__":
    a,b,N=map(int,sys.argv[1:])
    o1,o2,z,mv=run(a,b,N)
    for h in range(N): print(h,h%(2*b),(o1[h],o2[h]),"z",z[h],mv[h],"slack",h-o1[h]-o2[h])
