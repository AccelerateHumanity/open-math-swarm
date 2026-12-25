"""Independent check from the normal form of Prop. 1.1 (not from the author's script).
Element (v,m,s) of G(Z/n,J) = N x| Z/n : v bitmask over Z/n, m power of z, s shift.
Checks defining relations, order, u, and brute-forces ALL central subgroups avoiding z
for small n, to give the smallest quotient by a central subgroup keeping z."""
def grp(n,J):
    def om(u,v): return sum(1 for g in range(n) if u>>g&1 for h in range(g) if v>>h&1 and (g-h)%n in J)%2
    def srt(L):   # normal form of the word a_{L0} a_{L1}..., counting swaps of z-commuting pairs
        v=m=0
        for h in L:
            m+=om(v,1<<h); v^=1<<h
        return v,m%2
    def act(s,v): return srt([(g+s)%n for g in range(n) if v>>g&1])
    def mul(x,y):
        v,m,s=x; w,k,t=y; w2,e=act(s,w)
        return (v^w2,(m+k+e+om(v,w2))%2,(s+t)%n)
    return mul
def check(n,J):
    mul=grp(n,J); one=(0,0,0); z=(0,1,0); t=(0,0,1%n); a=(1,0,0)
    G=[(v,m,s) for v in range(2**n) for m in (0,1) for s in range(n)]
    import random; random.seed(1)
    for _ in range(20000):
        x,y,w=(random.choice(G) for _ in range(3)); assert mul(mul(x,y),w)==mul(x,mul(y,w))
    assert mul(a,a)==one==mul(z,z)
    for x in G: assert mul(x,z)==mul(z,x)
    p=one
    for h in range(n):
        q=(0,0,(-h)%n); assert mul(p,q)==one
        b=mul(mul(p,a),q)              # h a h^-1
        c=mul(mul(a,b),mul(a,b))       # [a,b], a and b involutions
        assert c==(z if h in J else one); p=mul(p,t)
    C=[x for x in G if mul(x,a)==mul(a,x) and mul(x,t)==mul(t,x)]
    inv=[x for x in C if x!=one and x!=z and mul(x,x)==one]
    return len(G),C,inv
if __name__=="__main__":
    print("n=5",check(5,{1,2,3,4}))
    print("n=2",check(2,{1})); print("n=1, J empty",check(1,set())); print("n=3",check(3,{1,2}))
    # quotient of order 160 by {1,u}: relations hold and z survives
    mul=grp(5,{1,2,3,4}); u=(31,0,0)
    G=[(v,m,s) for v in range(32) for m in (0,1) for s in range(5)]
    cos={x:min(x,mul(x,u)) for x in G}
    assert all(cos[mul(x,y)]==cos[mul(cos[x],cos[y])] for x in G for y in G)
    print("quotient order",len(set(cos.values())),"z survives",cos[(0,1,0)]!=cos[(0,0,0)])
