from sat_search import *
def closure(B,A,H,cap=400):
    n,ip=setup(B); A=set(A); todo=list(A)
    # simply-laced type entries integer symmetric: roots p a+q b, brute over rational via dihedral: reflect
    return A
for B,b,A in [([[2,-2,0],[-2,2,-1],[0,-1,2]],(9,14,12),[(0,0,1),(2,3,3),(12,19,16),(53,82,70),(72,111,95)]),
 ([[2,-1,-2],[-1,2,-1],[-2,-1,2]],(6,16,13),[(1,3,3),(3,8,6),(29,77,63),(66,175,142),(78,207,169),(41,3,27),(44,24,15),(66,56,23),(78,65,27)])]:
    n,ip=setup(B); print(b)
    for x in A: print(x,ip(x,x),[ip(x,y) for y in A], 'b:',ip(x,b))
    r=interval(B,b,6000); print(len(r[2]))
