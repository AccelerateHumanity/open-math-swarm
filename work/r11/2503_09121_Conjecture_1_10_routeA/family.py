# Numerical check of the general family in writeup.md (all Delta 3..24, several n and all admissible h).
def test(D,n,h):
    q=D//3; r=(D+q)//2; M=n+r+2*q-1
    O=set(range(1,2*q,2)); H=set(range(h,h+r))
    A=set(range(M+1))-O-{M-o for o in O}-H; B=range(n)
    S=set(range(D+q))|H|{x+n-1 for x in H}|set(range(M+n-D-q,M+n))
    assert len(A)==n
    deg=max(sum((s-b) in A for s in S) for b in B)
    size=len({a+b for a in A for b in B}-S)
    assert deg<=D and size<=2*n-1-2*D-r,(D,n,h,deg,size)
    return 2*n-size-1
for D in range(3,25):
    q=D//3; r=(D+q)//2; c=D+3*q+r
    losses={test(D,n,h) for n in range(2*c-2*q,2*c-2*q+8) for h in range(c,n+2*q-c+1)}
    print("Delta",D,"loss |A|+|B|-1-|A+_R B| =",losses,"conjectured max",5*D//2,"proved max",3*D-1)
