# odd N lower bound for 2606.13161 Conj 5: smooth one vertex of the lattice projection P_{N+1}
import sys
sys.argv=['x','none']
exec(open('torus.py').read().split("mode=sys.argv[1]")[0])
def lattice(L):
    V=[(x,y) for y in range(L) for x in range(2)]; id={v:i for i,v in enumerate(V)}
    al=[0]*(8*L)
    for (x,y),i in id.items():
        j=id[((x+1)%2,y)]; al[4*i+0]=4*j+2; al[4*j+2]=4*i+0
        k=id[(x,(y+1)%L)]; al[4*i+1]=4*k+3; al[4*k+3]=4*i+1
    return al
def smooth(al,v,pairs):
    al=al[:]
    for a,b in pairs:
        da,db=al[4*v+a],al[4*v+b]; al[da]=db; al[db]=da
    keep=[h for h in range(len(al)) if h//4!=v]; re={h:i for i,h in enumerate(keep)}
    return [re[al[h]] for h in keep]
for N in range(5,26,2):
    L=(N+1)//2; base=lattice(L)
    for pairs in (((0,1),(2,3)),((1,2),(3,0))):
        al=smooth(base,0,pairs)
        ok=valid(al,N); 
        sg,phi=info(al,N); fd=sorted(len(c) for c in [None] if False) 
        # face degrees
        seen=[0]*len(al);deg=[]
        for h in range(len(al)):
            if not seen[h]:
                k=0;j=h
                while not seen[j]: seen[j]=1;k+=1;j=phi[j]
                deg.append(k)
        print(N,pairs,"valid",ok,"2cut",two_cut(al,N),"c",comps(al,N),"target",N//2+2,"faces",sorted(deg))
    print(N+1,"lattice c",comps(base,N+1),"valid",valid(base,N+1),"2cut",two_cut(base,N+1))
