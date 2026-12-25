from sat2 import solve
# coords: (a,b,w)
B=lambda p:[(p,1),(tuple(-t for t in p),1)]
A=lambda p:[(p,1),(tuple(-t for t in p),0)]
base=A((1,0,0))+A((0,1,0))
def notB(p): return lambda P,V:[[-V[p],-V[tuple(-t for t in p)]]]
nb=notB((1,-1,0))
w3=B((0,0,1))+B((1,0,1))+B((0,1,1))
for name,h,ex in [("bad pair, all known",base+B((1,1,0)),lambda P,V:nb(P,V)),
 ("w, 2w not in B",base+w3+B((1,1,0)),lambda P,V:nb(P,V)+notB((0,0,2))(P,V)),
 ("w, a+w in B, 2w notin B",A((1,0,0))+B((0,0,1))+B((1,0,1)),lambda P,V:notB((0,0,2))(P,V))]:
    for N in (2,3,4):
        r=solve(N,3,h,extra=ex); print(name,N,r[0], sorted([p for p in __import__('itertools').product(range(-N,N+1),repeat=3) if p not in r[1]],key=lambda p:sum(map(abs,p)))[:20] if r[0] else '')
        if not r[0]:
            c=solve(N,3,h,core=True,extra=ex)[1];print(*c,sep='\n');break
