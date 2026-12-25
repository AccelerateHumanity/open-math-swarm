# Independent sanity check of T0 as defined in solution.lean (finite window), and of the residue
# facts used for the remark on finite B' (A' a periodic set).
def pos(t,r):
    if not r: return (t<0 and t%9 in(0,3)) or t in(0,2) or (t>=12 and t%9 in(3,6))
    return (t<0 and t%9==2) or t in(4,6) or (t>=12 and t%9==5)
N=900; cov={}
for t in range(-N,N):
    for r in(0,1):
        if pos(t,r):
            c=tuple(t+d for d in((0,4,5) if r else (0,1,5)))
            for x in c: cov.setdefault(x,[]).append(c)
assert all(len(cov.get(x,[]))==1 for x in range(-N+10,N-10)); print("T0 tiles window: ok")
# X periodic with period multiple of 9: compatible with left copies, right copies (far away), and the middle block.
S=9*20 ; par={}
def f(x):
    while par.setdefault(x,x)!=x: x=par[x]
    return x
W=range(-90,90)
for x in W:
    for s in(-S,0,S):
        c=[y-s for y in cov[x+s][0]]
        for y in c: par[f(y)]=f(x)
cl={}
for x in range(-60,60): cl.setdefault(f(x),[]).append(x)
big=max(cl.values(),key=len)
print("largest forced class: residues mod 9:",sorted({x%9 for x in big}),
 "contains all residues 0,1,2,5,6,7 in [-60,60):",all(x in big for x in range(-60,60) if x%9 in(0,1,2,5,6,7)))
