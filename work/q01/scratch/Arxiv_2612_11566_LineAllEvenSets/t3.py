import sys; sys.path.insert(0,sys.path[0])
import lae,time,itertools; from lae import *
# cone pools {(k p, k)}: planar pool X, scale set K, optional apex and k=0 layer
lae.setprime(60); P=lae.P; z60=root(60)
z5=pow(z60,12,P); phi=(-(pow(z5,2,P)+pow(z5,3,P)))%P; ip=(phi-1)%P
def rep(name,pts,G,maxn=None,tl=150):
    t=time.time(); r,S=solve(pts,G,maxn=maxn,tl=tl); print(name,'max',maxn,'pool',len(set(pts)),r,len(S) if isinstance(S,list) else S,round(time.time()-t,1),flush=True)
    if r=='FOUND' and len(S)<=40: print(S,flush=True)
    return S
def cone(X,K,extra=()): return [(k*x%P,k*y%P,k%P) for k in K for x,y in X]+[(x%P,y%P,0) for x,y in extra]
g5=[(a,b) for a in range(-2,3) for b in range(-2,3)]
hexa=[(x,y) for x in range(-3,4) for y in range(-3,4) if abs(x+y)<=3 or True and abs(x-y)<=0]
hexs=[(x,y) for x in range(-3,4) for y in range(-3,4) if abs(x+y)<=3]
c3=lambda p:(p[1],(-p[0]-p[1])%P,p[2]); fl=lambda p:(p[1],p[0],p[2])
up=lambda p:(-p[0]%P,-p[1]%P,-p[2]%P)
def rg(m,r): 
    z=pow(z60,60//m,P); zi=pow(z,-1,P); return [(r*pow(z,k,P)%P,r*pow(zi,k,P)%P) for k in range(m)]
zz=z5; zzi=pow(z5,-1,P); c5=lambda p:(p[0]*zz%P,p[1]*zzi%P,p[2])
pent=[q for r in (1,phi,phi*phi%P) for q in rg(10,r)]+[(0,0)]
Ks={'K5':[-16,-9,9,12,16],'K6':[-16,-12,-9,9,12,16],'K8':[-16,-12,-9,-8,8,9,12,16],'K2':[-4,-2,-1,1,2,4],'Kphi':[-phi*phi,-phi,-1,1,phi,phi*phi]}
for kn,K in Ks.items():
    for xn,X,gs in (('hex',hexs,{'C3':[c3],'S3':[c3,fl]}),('pent',pent,{'C5':[c5],'D5':[c5,fl]}),('g5',g5,{'fl':[fl],'1':[]})):
        for gn,G in gs.items():
            for m in (None,38):
                rep(f'cone {kn} {xn} {gn}',cone(X,K,X),G,m)
