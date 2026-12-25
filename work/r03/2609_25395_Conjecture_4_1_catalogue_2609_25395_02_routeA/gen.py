# inversion lists for the Lean file: positive roots x with w x < 0
def s(i,v):
    x,y,z=v
    return [(-x+2*y,y,z),(x,-y+2*x+2*z,z),(x,y,-z+2*y)][i]
def act(w,v):
    for i in reversed(w): v=s(i,v)
    return v
e=[(1,0,0),(0,1,0),(0,0,1)]
for w in ([2,0],[1,0,2],[0,2,1,2,1,0,2,1,0,2],[0,2,1,0,2,1,0,2,1,0,2]):
    L=[]
    for k in range(len(w)): L.append(act(w[k+1:][::-1],e[w[k]]))
    assert len(set(L))==len(w) and all(max(act(w,x))<=0 for x in L); print(w,L)
g=[0,2,1,0,2,1]; print(act(g,e[0]),act(g,e[2]),act([0,2],e[1]),act([0,2,1,0,2],e[1]))
