import sys,matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
from matplotlib.collections import PolyCollection
def mul(p,q): return (p[0]*q[0]-p[1]*q[1],p[0]*q[1]+p[1]*q[0]+p[1]*q[1])
def load(fn,k=-1):
    s=open(fn).read().strip().split('\n')[k].split(); A,B,f=map(int,s[:3]); col={}
    for t in s[4:]:
        c,v=t.split(':'); col[tuple(map(int,c.split(',')))]=int(v)
    return A,B,f,col
def cover(A,B,col):
    L=mul((A,B),(1,1)); N3=3*(A*A+A*B+B*B); con=(L[0]+L[1],-L[1])
    def red(z):
        w=mul(z,con); t=mul(L,(w[0]//N3,w[1]//N3)); return (z[0]-t[0],z[1]-t[1])
    full={}
    for z,c in col.items():
        for _ in range(3): full[red(z)]=c; z=mul((-1,1),z)
    return lambda z: full[red(z)]
def sgn(p):
    a,b,c=p
    if len({a,b,c})<3: return None
    d=6-a-b-c; q=[a,b,c,d]; return sum(q[i]>q[j] for i in range(4) for j in range(i+1,4))%2
if __name__=='__main__':
    A,B,f,col=load(sys.argv[1]); g=cover(A,B,col); R=int(1.15*(A+B))
    P=[];C=[]; X=lambda z:(z[0]+z[1]/2,z[1]*3**.5/2)
    for x in range(-R*2,R*2):
        for y in range(-R*2,R*2):
            q=X((x,y))
            if abs(q[0])>1.5*R or abs(q[1])>1.5*R: continue
            for tri in(((x,y),(x+1,y),(x,y+1)),((x+1,y),(x+1,y+1),(x,y+1))):
                P.append([X(t) for t in tri]); C.append('#444' if sgn([g(t) for t in tri]) else '#fd8')
    fig,ax=plt.subplots(figsize=(11,11)); ax.add_collection(PolyCollection(P,facecolors=C,edgecolors='#999',linewidths=.2))
    from itertools import product
    for i,j in product(range(-3,4),repeat=2):
        z=X(mul((A,B),(i,j))); ax.plot(*z,'o',color=['r','b','g'][(i-j)%3],ms=8)
    ax.set_xlim(-1.4*R,1.4*R);ax.set_ylim(-1.4*R,1.4*R);ax.set_aspect('equal');ax.set_title(f'{A}+{B}a f={f} eta={f*f/2/(A*A+A*B+B*B):.2f}');fig.savefig(sys.argv[2],dpi=70,bbox_inches='tight')
