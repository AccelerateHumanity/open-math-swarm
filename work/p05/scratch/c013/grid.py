# Fav(G_n(K)) by exact point tracking: random slope t in (0,1), random point x of the line,
# keep all level-j squares whose projection (x-coordinate + t*y) contains the point (big integers).
import random,sys
random.seed(7)
def survive(K,S):
    n=len(K); out=[0.0]*(n+1)
    bits=sum(2*k.bit_length() for k in K)+64
    for _ in range(S):
        T=random.getrandbits(bits); one=1<<bits       # t=T/one
        x=random.randrange(one+T)
        out[0]+=1+T/one
        cur={x:1}                                      # offsets in units of the current square
        for j,k in enumerate(K):
            new=set()
            for y in cur:
                # k^2*(y - i/k - jj*t/k) in [0,1+t]  -> z=k^2 y - k(i+jj t)
                z0=k*k*y
                for jj in range(k):
                    z=z0-k*jj*T
                    i=z//(k*one)
                    while i>=0:
                        if i<k:
                            w=z-k*i*one
                            if 0<=w<=one+T:new.add(w)
                            elif w>one+T:break
                        i-=1
            cur=new
            if not cur:break
            out[j+1]+=1+T/one
    return [o/S for o in out]
S=1500
for name,K in [('k=2',[2]*24),('k=3',[3]*24),('k=5',[5]*24),('k=10',[10]*24),('k=30',[30]*24),
  ('2,3,4..',list(range(2,26))),('powers2',[2**(1+j%6) for j in range(24)]),('2,30 alt',[2,30]*12)]:
    r=survive(K,S)
    print(name,[round(r[i],3) for i in (0,1,2,4,8,12,16,24)],'n*F at 24:',round(24*r[24],2),flush=True)
