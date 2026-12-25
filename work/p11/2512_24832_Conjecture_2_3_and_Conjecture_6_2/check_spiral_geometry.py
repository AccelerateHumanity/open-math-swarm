# geometric test: build the spiral in the hyperboloid model by the fan rule, check distances & edge counts
import numpy as np, math
def run(k,n):
    al=2*math.pi/k; c=math.cos(al)/(1-math.cos(al)); s=math.sqrt(c*c-1)
    J=np.diag([1.,1.,-1.]); ip=lambda u,v:u@J@v
    def rot(p,q,t): # rotate q about p by t (Lorentz)
        a=q+ip(q,p)*p            # tangent part at p
        cr=J@np.cross(J@p,J@a)   # Lorentz cross, tangent, orthogonal to a
        cr=J@np.cross(p,a)
        return -ip(q,p)*p+math.cos(t)*a+math.sin(t)*cr
    v=[np.array([0,0,1.]),np.array([s,0,c])]
    v.append(rot(v[0],v[1],-al)); a=[0,1,2]; i=0
    while len(v)<n:
        m=len(v)-1; q=v[m]; J_=k-2-a[i]
        for t in range(J_): q=rot(v[i],q,-al); v.append(q)
        a+=[2]*(J_-1)+[3]; i+=1
    V=np.array(v[:n]); G=-(V@J@V.T); np.fill_diagonal(G,1e9)
    assert G.min()>c-1e-4*c, (k,G.min(),c)
    E=np.abs(G-c)<1e-4*c
    back=[int(E[r,:r].sum()) for r in range(n)]
    assert back==a[:n],(k,back[:20],a[:20])
for k,n in [(7,400),(8,400),(9,400),(10,400),(13,400)]: run(k,n); print(k,n,"ok")
