# draw.py file.txt out.png : planar unfolding of a coloring found by anneal, cone points marked
import sys
import matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
from matplotlib.collections import PolyCollection, LineCollection
def mul(p,q): return (p[0]*q[0]-p[1]*q[1], p[0]*q[1]+p[1]*q[0]+p[1]*q[1])
def load(fn):
    t=open(fn).read().split(); a,b,f=int(t[0]),int(t[1]),int(t[2])
    col={}
    for s in t[4:]:
        z,c=s.split(':'); x,y=z.split(','); col[(int(x),int(y))]=int(c)
    N=a*a+a*b+b*b; L=mul((a,b),(1,1)); Lc=(L[0]+L[1],-L[1])
    def red(z):
        w=mul(z,Lc); q=(w[0]//(3*N),w[1]//(3*N)); t=mul(L,q); return (z[0]-t[0],z[1]-t[1])
    def canon(z):
        r=[red(z)]; c=z
        for _ in range(2): c=mul((-1,1),c); r.append(red(c))
        return min(r)
    return a,b,f,(lambda z: col[canon(z)])
def color(C,x,y,up):
    # orientation of the 4-coloring on a triangle
    v=[(x,y),(x+1,y),(x,y+1)] if up else [(x+1,y),(x+1,y+1),(x,y+1)]
    p=[C(z) for z in v]; assert len(set(p))==3
    m=({0,1,2,3}-set(p)).pop(); perm=p+[m]; inv=sum(perm[i]>perm[j] for i in range(4) for j in range(i+1,4)); return inv%2
if __name__=="__main__":
    a,b,f,C=load(sys.argv[1]); R=int(max(a,b)*1.25)+2; s3=3**.5/2; P=[];K=[]
    X=lambda x,y:(x+y/2,y*s3)
    c0=mul((a,b),(1,1)); cx,cy=X(c0[0]/2,c0[1]/2)
    for y in range(-3*R,3*R):
        for x in range(-3*R,3*R):
            px,py=X(x,y)
            if abs(px-cx)<R and abs(py-cy)<R:
                P.append([X(x,y),X(x+1,y),X(x,y+1)]);K.append(color(C,x,y,1))
                P.append([X(x+1,y),X(x+1,y+1),X(x,y+1)]);K.append(color(C,x,y,0))
    fig,ax=plt.subplots(figsize=(10,10)); ax.add_collection(PolyCollection(P,facecolors=['#444' if k else '#eed' for k in K],edgecolors='#999',linewidths=.3))
    rh=[(0,0),(a,b),c0,mul((a,b),(0,1))]; q=[X(*z) for z in rh]; ax.add_collection(LineCollection([[q[i],q[(i+1)%4]] for i in range(4)],colors='r'))
    for i in range(-3,4):
        for j in range(-3,4):
            u,v=X(*mul((a,b),(i,j)))
            ax.plot(u,v,'ro' ,ms=5)
    ax.set_xlim(cx-R+1,cx+R-1);ax.set_ylim(cy-R+1,cy+R-1);ax.set_aspect('equal');ax.set_title(f"{a}+{b}a f={f}");fig.tight_layout();fig.savefig(sys.argv[2],dpi=70)
