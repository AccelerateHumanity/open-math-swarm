# closure of two-terminal networks (cofacial, v-w connected) under parallel (Hadamard) and series (matrix product), entries<=T
import pickle,sys
T=int(sys.argv[1]); 
G=pickle.load(open('gadgets2.pkl','rb'))
# marked graphs (a,b): in/out counts of planar connected marked graph
Mk={}
for (p,q,r,t),(n,E,v,w) in G.items():
    Mk.setdefault((p+r,q+t),(E,v)) # v root: in = p+r, out = q+t
Mk={k:v for k,v in Mk.items() if k[1]<=T}; Mk[(1,1)]=([],0)
C={}  # matrix -> recipe
N={}
for (a,b) in Mk:
    for (c,d) in Mk:
        if b*d<=T and (b,d)!=(1,1): N[(a*c,b*c,a*d,b*d)]=('N',(a,b),(c,d)) # v has (a,b), w has (c,d)
by={i:[] for i in range(T+1)}; byN={i:[] for i in range(T+1)}
for m in N: byN[m[3]].append(m)
pend={i:[] for i in range(T+1)}
for m,g in G.items():
    if m[3]<=T: pend[m[3]].append((m,('G',)+tuple(g)))
def had(a,b): return tuple(x*y for x,y in zip(a,b))
def ser(B,A): p,q,r,t=B; a,b,c,d=A; return (p*a+q*c,p*b+q*d,r*a+t*c,r*b+t*d)
def add(m,rec):
    if m[3]<=T and m not in C: C[m]=rec; new.append(m)
for t in range(1,T+1):
    new=[]
    for m,r in pend[t]: add(m,r)
    i=0
    while i<len(new):
        m=new[i]; i+=1; assert m[3]>=t
        if m[3]>t: pend[m[3]].append((m,C.pop(m))); continue
        by[t].append(m)
        for t2 in range(1,min(t,T//t)+1):
            for o in by[t2][:]:
                add(had(m,o),('H',m,o)); add(ser(m,o),('S',m,o)); add(ser(o,m),('S',o,m))
        for t2 in range(1,T//t+1):
            for o in byN[t2]: add(had(m,o),('P',m,o))
print(len(C)); pickle.dump(C,open('closure.pkl','wb'))
import collections
pickle.dump({m:0 for m in C},open('clos_keys.pkl','wb'))
