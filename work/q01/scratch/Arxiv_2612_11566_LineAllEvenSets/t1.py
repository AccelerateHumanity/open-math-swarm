import sys; sys.path.insert(0,sys.path[0])
import lae,time; from lae import *
lae.setprime(60); 
z5=root(5); phi=(-(pow(z5,2,lae.P)+pow(z5,3,lae.P)))%lae.P
print('phi ok',(phi*phi-phi-1)%lae.P)
P=lae.P
def Z(a,b): return (a+b*phi)%P
neg=lambda p:tuple(-x%P for x in p)
cyc=lambda p:(p[1],p[2],p[0]); 
# planar sanity: smallest planar all-even via prism trick: use planar solver w/o spanning -> here test 2 layers
def rep(name,*a,**k):
    t=time.time(); r,S=solve(*a,**k); print(name,r,len(S) if isinstance(S,list) else S,round(time.time()-t,1),flush=True); return S
for n in (3,4):
    g=[(a,b,c) for a in range(n) for b in range(n) for c in range(n)]
    rep(f'grid{n}',g,tl=200)
for n in (2,3):
    g=[(a%P,b%P,c%P) for a in range(-n,n+1) for b in range(-n,n+1) for c in range(-n,n+1)]
    s1=lambda p:(-p[0]%P,p[1],p[2]); s2=lambda p:(p[0],-p[1]%P,p[2])
    r2=lambda p:(-p[0]%P,-p[1]%P,p[2])
    for nm,G in dict(inv=[neg],cyc=[cyc],cycinv=[cyc,neg],V4=[s1,s2],T=[cyc,r2],Th=[cyc,s1]).items():
        rep(f'cube{n} {nm}',g,G,tl=150)
