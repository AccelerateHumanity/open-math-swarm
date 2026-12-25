from crim import *
import sys
N=int(sys.argv[1])
def nm(l):
    # code: multiplicity steps
    return str(l)
for n in range(2,N+1):
    S=R(n,n,n-1); P=R(n+1,n,n-1)
    print('n',n,'S',g(S),'opts by deleted row len n..1:',[g(S[:i]+S[i+1:]) for i in range(n)])
    print('   PS',g(P),'rows:',[g(P[:i]+P[i+1:]) for i in range(1,n+1)],'cols:',[g(tuple(y for y in (x-(x>=j) for x in P) if y)) for j in range(1,n+1)],len(memo),flush=True)
