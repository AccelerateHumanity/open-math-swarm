import sys; sys.path.insert(0,sys.path[0])
import lae,time,itertools; from lae import *
# prisms: rings of regular m-gon points at several radii (Z[phi] multiples) and heights
lae.setprime(60); P=lae.P; z60=root(60)
z5=pow(z60,12,P); phi=(-(pow(z5,2,P)+pow(z5,3,P)))%P; ip=(phi-1)%P
def rep(name,pts,G,maxn=None,tl=120):
    t=time.time(); r,S=solve(pts,G,maxn=maxn,tl=tl); print(name,'pool',len(set(pts)),r,len(S) if isinstance(S,list) else S,round(time.time()-t,1),flush=True); return S
def ring(m,r,h,off=0):
    z=pow(z60,60//m,P); o=pow(z60,off,P); oi=pow(o,-1,P); zi=pow(z,-1,P)
    return [(r*o*pow(z,k,P)%P, r*oi*pow(zi,k,P)%P, h%P) for k in range(m)]
def rot(m):
    z=pow(z60,60//m,P); zi=pow(z,-1,P)
    return lambda p:(p[0]*z%P,p[1]*zi%P,p[2])
flip=lambda p:(p[1],p[0],p[2]); up=lambda p:(p[0],p[1],-p[2]%P)
inv=lambda p:tuple(-x%P for x in p)
R5=[1,phi,phi*phi%P,ip]
H={'3':[-1,0,1],'4':[-3,-1,1,3],'5':[-2,-1,0,1,2],'phi':[-phi,-1,0,1,phi],'phi6':[-phi*phi,-phi,-1,1,phi,phi*phi],'ip':[-phi,-1,-ip,ip,1,phi]}
for m in (5,10):
  for hn,hs in H.items():
    pts=[q for r in R5 for h in hs for q in ring(m,r,h)]+[(0,0,h%P) for h in hs]
    for gn,G in dict(C5v=[rot(5),flip],C5=[rot(5)],C5h=[rot(5),flip,up],C5i=[rot(5),flip,inv]).items():
        rep(f'pent m={m} H={hn} {gn}',pts if gn!='C5i' or m==10 else [q for q in pts]+[inv(q) for q in pts],G)
w3=[1,2,3]
for hn in ('3','4','5'):
    a=[(x+y*pow(z60,10,P))%P for x in range(-3,4) for y in range(-3,4)]
    zi=pow(z60,50,P); pts=[((x+y*pow(z60,10,P))%P,(x+y*zi)%P,h%P) for x in range(-3,4) for y in range(-3,4) if abs(x+y)<=3 for h in H[hn]]
    for gn,G in dict(C3=[rot(3)],C3v=[rot(3),flip],C6=[rot(6)],C6v=[rot(6),flip]).items(): rep(f'hex {hn} {gn}',pts,G)
