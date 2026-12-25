from minratio import *
# T_eps = conv(0, eps e3, e1, e1+e2); ratio is computed after rescaling only the starts, geometry is exact
for e in (1,.3,.1,.03):
    V=np.array([[0,0,0],[0,0,e],[1,0,0],[1,1,0.]])
    b=solve(V,25,seed=5); print(e,b[0],flush=True)
