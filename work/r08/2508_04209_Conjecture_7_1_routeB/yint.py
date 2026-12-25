# interval of admissible y=x_i-x_j for pointwise inequality (a-1-thb)_+ + y*min(b,1-a) <= G  [sign convention: if y<0 roles swap]
import numpy as np
N=241
def interval(f1,t1,f2,t2):
    p1=f1+t1;p2=f2+t2
    rm=np.sqrt(f1*f2);qm=np.sqrt(t1*t2);r,q=np.meshgrid(np.linspace(-rm,rm,N),np.linspace(-qm,qm,N))
    ok=(r+q)**2<=(1-p1)*(1-p2)+1e-12
    r=r[ok];q=q[ok]
    al=p1-r-q;be=p2-r-q;a1=f1-r;b1=f2-r
    G=(a1*be+al*b1)/2+q/2*((r+q-f1)/(1-t1)+(r+q-f2)/(1-t2))
    E=np.maximum(al+be-1-(t1+t2)/2,0)
    D=G-E
    def bd(m): # y*m<=D
        pos=m>1e-9;neg=m<-1e-9;z=~(pos|neg)
        hi=(D[pos]/m[pos]).min() if pos.any() else 99
        lo=(D[neg]/m[neg]).max() if neg.any() else -99
        if z.any() and D[z].min()<-1e-7: return 1,-1
        return lo,hi
    lo,hi=bd(np.minimum(be,1-al)); L2,H2=bd(np.minimum(al,1-be))
    # y>=0 allowed in [max(lo,0),hi]; y<=0 : -y in [max(L2,0),H2]
    S=[]
    if max(lo,0)<=hi+1e-9:S.append((max(lo,0),hi))
    if max(L2,0)<=H2+1e-9:S.append((-H2,-max(L2,0)))
    return S
if __name__=="__main__":
    rng=np.random.default_rng(0)
    for (a,b) in [((.9,0),(.1,.6)),((.5,0),(.2,0)),((.3,.5),(.1,.5)),((.05,.8),(.05,.4)),((.5,.2),(.2,.5)),((.5,.4),(.5,.1)),((.95,0),(0,.75)),((0.4,.3),(.1,0)),((0,.8),(.1,0)),((.6,0),(.3,.6)),((0,.8),(0,.3))]:
        print(a,b,[tuple(np.round(s,4)) for s in interval(*a,*b)], 'phi^2/2(1-th):',round(a[0]**2/2/(1-a[1])-b[0]**2/2/(1-b[1]),4))
    c=0
    for _ in range(20000//4):
        u=rng.dirichlet([1,1,1]);v=rng.dirichlet([1,1,1])
        if not interval(u[0],u[1],v[0],v[1]): 
            c+=1
            if c<6:print("empty",np.round(u,3),np.round(v,3))
    print("empty count",c)
