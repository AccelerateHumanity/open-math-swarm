"""The example of the write-up, all gluings order preserving; plus checks of the checker on the dumplings D_0, D_2 of the paper."""
from tri import *
def op(i,j):
    a=[x for x in range(5) if x!=i]; b=[x for x in range(5) if x!=j]
    p=[0]*5; p[i]=j
    for x,y in zip(a,b): p[x]=y
    return tuple(p)
def ring(m):
    """m central pentachora in a ring, 3 double snapped balls on each: 4m pentachora"""
    gl=[]
    for c in range(m):
        gl.append((c,4,(c+1)%m,op(4,3)))
        for j in range(3):
            s=m+3*c+j
            gl+=[(s,0,s,op(0,1)),(s,2,s,op(2,3)),(s,4,c,op(4,j))]
    return 4*m,gl
def tr(i,j):
    p=list(range(5)); p[i],p[j]=p[j],p[i]; return tuple(p)
def dumpling(k):
    """copy of the construction in Appendix A of the paper"""
    gl=[]; n=6
    for i in range(5): gl.append((0,i,5-i,tr(i,4)))
    old=[1,2,3,4,5]; new=[]; par=0
    for _ in range(k):
        if par==len(old): old,new,par=new,[],0
        base=n; n+=4; new+=range(base,base+4)
        for i in range(4): gl.append((old[par],i,base+3-i,tr(i,4)))
        par+=1
    used={(s,i) for s,i,t,p in gl}|{(t,p[i]) for s,i,t,p in gl}
    for s in range(n):
        if (s,3) not in used:
            for i in range(2): gl.append((s,i,s,tr(i,3-i)))
    return n,gl
if __name__=="__main__":
    for name,(n,gl) in [("D_0",dumpling(0)),("D_2",dumpling(2))]+[("ring %d"%m,ring(m)) for m in range(1,7)]:
        assert closed(n,gl) and connected(n,gl)
        f,ok=fvector(n,gl); print(name,"f =",f,"pseudomanifold:",ok,"f0-f4/2 =",f[0]-n/2,"singular edge link chi:",[x for x in edge_links(n,gl) if x!=2])
