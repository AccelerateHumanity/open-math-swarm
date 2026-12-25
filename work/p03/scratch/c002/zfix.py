# Numerical sanity check for Conjecture 1(1) of 2609.33111: fixed points of zeta(s)e^{zs}
import mpmath as mp
mp.mp.dps=30
def F(s,z): return mp.zeta(s)*mp.exp(z*s)-s
# real z: count zeros of F in box [-1,0]x[T,T+H] by argument principle
def count(z,T,H,n=400):
    pts=[mp.mpc(-1,T)+ (mp.mpc(0,T)-mp.mpc(-1,T))*k/n for k in range(n)]
    pts+=[mp.mpc(0,T)+mp.mpc(0,H)*k/n for k in range(n)]
    pts+=[mp.mpc(0,T+H)+(mp.mpc(-1,T+H)-mp.mpc(0,T+H))*k/n for k in range(n)]
    pts+=[mp.mpc(-1,T+H)-mp.mpc(0,H)*k/n for k in range(n)]+[pts[0]]
    tot=0
    for a,b in zip(pts,pts[1:]):
        tot+=mp.im(mp.log(F(b,z)/F(a,z)))
    return tot/(2*mp.pi)
for z in [0,-1,-3,2]:
    print("z",z,"count in [-1,0]x[200,220]:",mp.nstr(count(z,200,20),5), "predicted ~",mp.nstr(20*(mp.log(200/(2*mp.pi))+ (-z))/(2*mp.pi),4))
# nonreal z: Lambert points s_k=-W_k(-z)/z, then Newton
for z in [1j, 1+1j, -1+0.5j, -2-1j]:
    out=[]
    for k in range(-40,41,8):
        s0=-mp.lambertw(-z,k)/z
        if mp.re(s0)<3: continue
        try:
            s=mp.findroot(lambda s:F(s,z),s0)
            out.append(mp.nstr(s,6))
        except Exception as e: pass
    print("z",z,out[:6])
