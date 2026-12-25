import sys, numpy as np, subprocess
n=int(sys.argv[1])
p=subprocess.Popen(['nauty-geng','-cq',str(n)],stdout=subprocess.PIPE)
iu=[(j,i) for i in range(n) for j in range(i)]  # graph6 column order: upper triangle by columns
best=[]  # (val, g6)
def process(lines):
    B=len(lines)
    data=np.frombuffer(b''.join(l[1:].ljust(((n*(n-1)//2)+5)//6) for l in lines),dtype=np.uint8).reshape(B,-1)-63
    bits=np.unpackbits(data[:,:,None],axis=2)[:,:,2:].reshape(B,-1)[:,:n*(n-1)//2]
    A=np.zeros((B,n,n))
    for e,(a,b) in enumerate(iu):
        A[:,a,b]=bits[:,e]; A[:,b,a]=bits[:,e]
    D=np.where(A>0,1.0,np.inf); 
    for i in range(n): D[:,i,i]=0
    for k in range(n):
        D=np.minimum(D,D[:,:,k:k+1]+D[:,k:k+1,:])
    t=D.sum(2)
    s=1/np.sqrt(t)
    M=np.eye(n)[None]-s[:,:,None]*D*s[:,None,:]
    ev=np.linalg.eigvalsh(M)
    return ev[:,1]
allv=[];allg=[]
buf=[]
for line in p.stdout:
    buf.append(line.strip())
    if len(buf)==100000:
        v=process(buf); i=np.argsort(v)[:5]; allv+=list(v[i]); allg+=[buf[j] for j in i]; buf=[]
if buf:
    v=process(buf); i=np.argsort(v)[:5]; allv+=list(v[i]); allg+=[buf[j] for j in i]
o=np.argsort(allv)[:4]
import networkx as nx
for j in o:
    G=nx.from_graph6_bytes(allg[j]); 
    print(n,allv[j],allg[j],sorted(d for _,d in G.degree()), nx.is_bipartite(G))
