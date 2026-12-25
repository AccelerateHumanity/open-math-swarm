# Count prefixes of the square-adjacent family 1-2qz+sum a_j z^j (m<=a_j<=h) that pass the
# necessary test: smallest completion has a nonpositive value on I0, largest completion is >=0 on I0.
# Floating point heuristic only (arXiv 2611.14517, Section 6).
import numpy as np, sys
def run(q,k,Lmax,cap=200000):
    h=q*q-2+k; m=h-2*q+2
    tm=(2*q+1-np.sqrt(4*q+1-4*k))/(2*(q*q+k)); tp=(2*q+1+np.sqrt(4*q+1-4*k))/(2*(q*q+k))
    t=np.linspace(tm,tp,400)
    base=1-2*q*t
    pre=[base]; L=2; out=[]
    while L<=Lmax and pre:
        new=[]
        tail=t**L
        for P in pre:
            for a in range(m,h+1):
                Q=P+a*tail
                fminus=Q+m*t**(L+1)/(1-t); fplus=Q+h*t**(L+1)/(1-t)
                if fminus.min()<=1e-12 and fplus.min()>=-1e-12:
                    new.append(Q)
        pre=new; out.append((L,len(pre)))
        if len(pre)>cap: break
        L+=1
    return h,out
for q,k in [(5,0),(5,1),(5,2),(4,2),(8,1),(9,2),(8,0),(9,1)]:
    h,o=run(q,k,int(sys.argv[1]) if len(sys.argv)>1 else 14,cap=60000)
    print(h,o,flush=True)
