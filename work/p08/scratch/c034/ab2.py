import numpy as np
def v(a,c,N=60):
    r=[0]+[(a+c)/k-a/(k+1) for k in range(1,N+1)]; e=[1.]+[0]*N
    for n in range(1,N+1): e[n]=-sum(k*r[k]*e[n-k] for k in range(1,n+1))/n
    return [-x for x in e[1:]]
if __name__=="__main__":
    mv={};rg=9;badr=[]
    for c in np.linspace(0,.95,96):
        for a in np.linspace(max(2-c,1e-9),min(2.2997,2.9528-c),60):
            if a+c<2: continue
            d=v(a,c); m=min(range(2,60),key=lambda n:d[n])
            if min(d[2:])<0: badr.append((round(c,3),round(a,3),round(a+c,3),m,d[m]))
            g=d[3]-(1-(1-c)/a)*d[2]
            if min(d[2:])>=0: rg=min(rg,g)
    print("neg taylor coeff points",len(badr),badr[:5],badr[-5:]); 
    for c0 in (0,.05,.1,.2,.3,.4,.5): 
        b=[x for x in badr if abs(x[0]-c0)<1e-6]; print(c0,b[:1],b[-1:])
    print("min g where v>=0",rg)
