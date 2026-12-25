# numerical SDP at N=7 with the kernel of the construction removed (or not)
from numeric import *
import scipy.linalg as sl
red=len(sys.argv)<2
Bs=[]
for (k,M),fl in zip(d['types'],d['flags']):
    R=rooted(k,M,fl,(7-k)//2)
    if R and red: Bs.append(sl.null_space(np.array([v for c,v in R])))
    else: Bs.append(np.eye(len(fl)))
nH=len(d['adjs'])
out=open(T+'p.dat-s','w')
sizes=[B.shape[1] for B in Bs]
nb=len(sizes)
out.write(f"{nH}\n{nb+1}\n"+" ".join(map(str,sizes))+f" -{nH+1}\n")
out.write(" ".join(repr(-t/7) for t in d['target'])+"\n")
out.write(f"0 {nb+1} {nH+1} {nH+1} -1\n")
for h in range(nH):
    for t,B in enumerate(Bs):
        c=d['D'][t][h]
        if not c: continue
        k=d['types'][t][0]; A=np.zeros((B.shape[0],)*2)
        for (i,j),x in c.items(): A[i,j]=A[j,i]=x/d['norm'][k]*20
        A=B.T@A@B
        for i in range(len(A)):
            for j in range(i,len(A)):
                if abs(A[i,j])>1e-14: out.write(f"{h+1} {t+1} {i+1} {j+1} {A[i,j]:.17g}\n")
    out.write(f"{h+1} {nb+1} {h+1} {h+1} 1\n{h+1} {nb+1} {nH+1} {nH+1} -1\n")
out.close()
np.save(T+'Bs.npy',np.array(Bs,dtype=object),allow_pickle=True)
