# For each n, simple non-alternating T with |T| | n!/2 and every prime in (n/2,n] dividing |T|
import sys
from math import isqrt,gcd
from sympy import primerange,factorint
sys.setrecursionlimit(9999)
def orders(n,vp):
    """yield (name,|T|) for all Lie type T with |T|_{p0} <= (n!)_{p0} (superset is fine)"""
    for p0 in vp:
        E=vp[p0]
        for f in range(1,E+1):
            q=p0**f
            def P(l,s=1):
                r=1
                for i in l:r*=q**i-(s**i)
                return r
            l=1
            while f*l*(l+1)//2<=E:
                Nn=q**(l*(l+1)//2)
                yield f"L{l+1}({q})",Nn*P(range(2,l+2))//gcd(l+1,q-1)
                if l>=2: yield f"U{l+1}({q})",Nn*P(range(2,l+2),-1)//gcd(l+1,q+1)
                l+=1
            l=2
            while f*l*l<=E:
                yield f"S{2*l}({q})",q**(l*l)*P(range(2,2*l+1,2))//gcd(2,q-1); l+=1
            l=4
            while f*l*(l-1)<=E:
                b=q**(l*(l-1))*P(range(2,2*l-1,2))
                yield f"O{2*l}+({q})",b*(q**l-1)//gcd(4,q**l-1)
                yield f"O{2*l}-({q})",b*(q**l+1)//gcd(4,q**l+1); l+=1
            for nm,N,d,z in [("G2",6,[2,6],1),("F4",24,[2,6,8,12],1),("E6",36,[2,5,6,8,9,12],gcd(3,q-1)),("E7",63,[2,6,8,10,12,14,18],gcd(2,q-1)),("E8",120,[2,8,12,14,18,20,24,30],1)]:
                if f*N<=E: yield f"{nm}({q})",q**N*P(d)//z
            if f*12<=E: yield f"3D4({q})",q**12*(q**8+q**4+1)*(q**6-1)*(q*q-1)
            if f*36<=E: yield f"2E6({q})",q**36*(q**12-1)*(q**9+1)*(q**8-1)*(q**6-1)*(q**5+1)*(q*q-1)//gcd(3,q+1)
            if p0==2 and f%2 and f>1 and 2*f<=E: yield f"Sz({q})",q*q*(q*q+1)*(q-1)
            if p0==3 and f%2 and f>1 and 3*f<=E: yield f"R({q})",q**3*(q**3+1)*(q-1)
            if p0==2 and f%2:
                o=q**12*(q**6+1)*(q**4-1)*(q**3+1)*(q-1)
                if q==2:o//=2
                if 12*f-1<=E: yield f"2F4({q})'",o
SP=dict(M11=7920,M12=95040,J1=175560,M22=443520,J2=604800,M23=10200960,HS=44352000,J3=50232960,M24=244823040,McL=898128000,He=4030387200,Ru=145926144000,Suz=448345497600,ON=460815505920,Co3=495766656000,Co2=42305421312000,Fi22=64561751654400,HN=273030912000000,Ly=51765179004000000,Th=90745943887872000,Fi23=4089470473293004800,Co1=4157776806543360000,J4=86775571046077562880,Fi24=1255205709190661721292800,B=4154781481226426191177580544000000,M=808017424794512875886459904961710757005754368000000000)
if __name__=="__main__":
    lo,hi=map(int,sys.argv[1:])
    F=1
    for i in range(3,lo):F*=i
    for n in range(lo,hi+1):
        if n>=3:F*=n
        ps=list(primerange(2,n+1)); vp={}
        for p in ps:
            e=0;m=n
            while m: m//=p;e+=m
            vp[p]=e
        vp[2]-=1
        big=[p for p in ps if 2*p>n]
        B=1
        for p in big:B*=p
        res=[]
        for nm,o in list(SP.items())+list(orders(n,vp)):
            if o<60 or o%B: continue
            if F%o==0: res.append(nm)
        if res or len(big)<2: print(n,big,res,flush=True)
    print("done",lo,hi)
