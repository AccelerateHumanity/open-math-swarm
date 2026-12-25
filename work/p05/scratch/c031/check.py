import numpy as np
def M(f,w,r,xs,nt=20000,chunk=20):
    n=len(f);F=np.concatenate([[0],np.cumsum(f)]);P=lambda y:np.interp(y,np.arange(n+1),F)
    ts=np.geomspace(1e-3,60*n,nt)
    out=[]
    for x in xs:
        s=sum(wi*(P(x+ts*ri)-P(x-ts*ri))/(2*ts*ri) for wi,ri in zip(w,r))
        out.append((s.max(),ts[s.argmax()]))
    return np.array(out)
import re
last=[l for l in open('maxvar.log') if l[0].isdigit()][-1]
print(last)
b=[ [float(z) for z in re.split(r'[ ,]+',q.strip()) if z] for q in re.findall(r'\[(.*?)\]',last)]
w,r,f=map(np.array,b); w=w/w.sum()
n=len(f); vf=np.abs(np.diff(np.concatenate([[0],f,[0]]))).sum()
for h,nt in [(0.25,260),(0.25,20000),(0.05,20000)]:
    xs=np.arange(-n,2*n+1e-9,h); o=M(f,w,r,xs,nt); m=o[:,0]
    print(h,nt,(np.abs(np.diff(m)).sum()+m[0]+m[-1])/vf)
# extrema
for i in range(1,len(m)-1):
    if (m[i]-m[i-1])*(m[i+1]-m[i])<0: print('ext x=%.2f M=%.6f t=%.3f'%(xs[i],m[i],o[i,1]))
