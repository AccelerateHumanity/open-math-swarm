# Li-Feng-Peng: lambda>=sqrt m => #triangular edges >= sqrt m. connected graphs from geng (isolated vertices/bipartite handled separately)
import sys,numpy as np,collections
bad=0;tight=[]
def flush(L):
    global bad
    A=np.array(L,dtype=float);m=A.sum((1,2))/2
    A2=A@A;te=((A2*A)>0).sum((1,2))/2
    c=(te>0)&(te*te<=m+1e-9)
    if not c.any(): return
    A=A[c];m=m[c];te=te[c];lam=np.linalg.eigvalsh(A)[:,-1]
    for a,mm,t,l in zip(A,m,te,lam):
        if l*l>=mm-1e-7:
            if t*t<mm-1e-9: bad+=1;print("BAD",mm,t,l*l,a.sum(0))
            else: tight.append((mm,t,round(l*l,5),sorted(a.sum(0))[::-1]))
L=[]
for s in sys.stdin:
    s=s.strip();n=ord(s[0])-63
    bits=[(ord(c)-63)>>(5-i)&1 for c in s[1:] for i in range(6)]
    A=np.zeros((n,n),dtype=np.int8);k=0
    for j in range(1,n):
        for i in range(j): A[i,j]=A[j,i]=bits[k];k+=1
    L.append(A)
    if len(L)==4000: flush(L);L=[]
if L: flush(L)
print("bad",bad,"tight",tight[:6],len(tight))
