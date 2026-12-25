def out(name,n,E): print(name,n,len(E),*[x for e in E for x in e])
def ring(k,kind):
    E=[];n=0;ends=[]
    for i in range(k):
        if kind=='digon': E+=[(n,n+1)]*2; ends.append((n,n+1)); n+=2
        if kind=='diamond': E+=[(n,n+1),(n,n+2),(n+1,n+2),(n+1,n+3),(n+2,n+3)]; ends.append((n,n+3)); n+=4
    for i in range(k): E.append((ends[i][1],ends[(i+1)%k][0]))
    return n,E
out("theta",2,[(0,1)]*3)
out("K4",4,[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)])
out("K33",6,[(a,b) for a in(0,1,2) for b in(3,4,5)])
out("prism",6,[(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(0,3),(1,4),(2,5)])
for k in range(2,7): out(f"digonring{k}",*ring(k,'digon'))
for k in (2,3): out(f"diamondring{k}",*ring(k,'diamond'))
out("petersen",10,[(i,(i+1)%5) for i in range(5)]+[(i,i+5) for i in range(5)]+[(5+i,5+(i+2)%5) for i in range(5)])
