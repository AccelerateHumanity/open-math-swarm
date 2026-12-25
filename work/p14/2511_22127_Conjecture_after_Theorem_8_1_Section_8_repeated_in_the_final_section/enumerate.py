"""Enumerate all semi-Heyting operations on small distributive lattices (given as
sublattices of a power set, elements = bitmasks) and test the conjecture."""
def run(name, L, stop=None):
    L=sorted(L); top=max(L); bot=min(L); P=[(y,z) for y in L for z in L]
    cand={(y,z):[w for w in L if y&w==y&z and (y!=z or w==top)] for y,z in P}
    P.sort(key=lambda p:(bin(p[0]|p[1]).count('1'),p))
    f={}; cnt=[0,0,0,0]
    def ok(p,w):
        y,z=p
        for x in L:
            q=(x&y,x&z)
            v=w if q==p else f[q]     # q precedes p in the order
            if x&w!=x&v: return False
        return True
    def rec(i):
        if i==len(P):
            cnt[0]+=1
            s={x:f[x,bot] for x in L}
            at1=all(s[f[s[x],x]]==top for x in L)
            com=all(f[s[x],s[y]]==f[s[y],s[x]] for x in L for y in L)
            cnt[1]+=at1; cnt[2]+= at1 and not com; cnt[3]+= com and not at1
            return
        p=P[i]
        for w in cand[p]:
            if ok(p,w):
                f[p]=w; rec(i+1); del f[p]
    rec(0)
    print(name,"algebras %d, AT1 %d, AT1 but not commutative on x* %d, converse failures %d"%tuple(cnt),flush=True)
run("chain2",[0,1]); run("chain3",[0,1,3]); run("chain4",[0,1,3,7])
run("2x2",[0,1,2,3]); run("2x2 + new top (not Stone)",[0,1,2,3,7]); run("new bottom + 2x2",[0,4,5,6,7])
run("2x3",[0,1,2,3,6,7])
