# independent re-check: integers only, logs nowhere. (A) and (R) re-derived from the proof text.
import json
from fractions import Fraction as Q
from math import comb,factorial,ceil
S='/home/user/open-math-swarm/work/q02/scratch/ErdosProblems_778/'
rows=[]
for f in('ranges.json','ranges2.json'):
    for a,b,k,p in json.load(open(S+f)): rows.append((int(a),int(b),k)+tuple(Q(str(x)) for x in p))
def A(n,k,r,g): return r*comb(n,k)*(1+g)**k < r**(k*(k-1)//2)
def An(n,k,r,g): return r*Q(n**k,factorial(k))*(1+g)**k < r**(k*(k-1)//2)
def final(M,k,r,g,t):
    D=1; M=Q(M)
    for _ in range(k):
        T=(1+1/g)*M/(3-r)
        M=((r-1)*(M-2-D)-M/g)/r-2*T/(t+1)
        M=Q(ceil(M)); D+=t      # actual sizes are integers
        if M<1: return M
    return M
bad=0
for a,b,k,r,g,t in rows:
    assert t.denominator==1 and 2<r<3 and g>0 and a<=b
    slope=((r-1)-1/g)/r-2*(1+1/g)/(3-r)/(t+1); assert slope>0
    if not A(b,k,r,g) or final(a,k,r,g,t)<1: bad+=1; print('BAD',a,b,k)
rows.sort(); reach=rows[0][0]-1; gaps=0
for x in rows:
    if x[0]>reach+1: gaps+=1; print('GAP',reach,x[0])
    reach=max(reach,x[1])
print('rows',len(rows),'bad',bad,'gaps',gaps,'from',rows[0][0],'to',reach,'k',min(x[2] for x in rows),max(x[2] for x in rows))
r,g,t=Q(14,5),Q(100),Q(2000)
def N(k):
    lo,hi=1,1
    while An(hi,k,r,g): hi*=2
    while hi-lo>1:
        m=(lo+hi)//2
        if An(m,k,r,g): lo=m
        else: hi=m
    return lo
n300=N(300); print('N300 %d  covered: %s  %.4e'%(n300,reach>=n300,n300))
# tail: exact slope and constants, then direct exact recursion for k=301..340
sl=((r-1)-1/g)/r-2*(1+1/g)/(3-r)/(t+1); print('slope',float(sl),sl>=Q(634,1000),'c',float((r-1)/r),'geom',float((r-1)/r/(1-sl)))
print('0.634^2*2.8 > 1.0608^2',Q(634,1000)**2*r>Q(10608,10000)**2)
print('300! >= 3*101^300',factorial(300)>=3*101**300)
c=Q(10608,10000)
print('k=301 (squared bound)',(Q(634,1000)**2*r)**301/r**2>(3*(2000*301+3)+1)**2,'ratio step',c>Q(3*(2000*302+3)+1,3*(2000*301+3)+1))
p=n300
for k in range(301,341):
    n=N(k); assert n>p; f=final(p+1,k,r,g,t); assert f>=1,(k,f); assert (p+1)**2>=r**(k-2); p=n
print('tail direct k=301..340 ok, last final size',f)
