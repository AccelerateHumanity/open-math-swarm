"""Independent recheck of the finite facts, and an end-to-end random test.
1. all 2^10 subsets A for H0 (edges written as sets, no shared code with the Lean file);
2. the general H (two K_{r+1}^{(r)} plus an (r-1|1) edge), r=4..7, k<=r-3;
3. direct test: edge-maximal H0-free 4-graphs G on n vertices (greedy, random and
   clique-biased edge orders); H0-freeness by backtracking; 1-tightness = connected with an edge."""
import itertools as I, random
def edges(s): return [frozenset(map(int,x)) for x in s.split()]
H0=edges("0134 0234 1234 0125 5689 5789 6789")
assert len(set(H0))==7 and all(len(e)==4 for e in H0)
# connectivity
S={0}
while True:
    T=S.union(*[e for e in H0 if e&S])
    if T==S: break
    S=T
assert S==set(range(10))
def one_cross(n,E,r,k):
    for m in range(1<<n):
        A={i for i in range(n) if m>>i&1}
        c=[e for e in E if k<=len(e&A)<=r-1]
        if len(c)==1: yield A,c[0]
L=list(one_cross(10,H0,4,1))
print("A with exactly one crossing edge:",[(sorted(A),sorted(e),len(e&A)) for A,e in L])
for A,e in L:
    assert len(e&A)!=2 and (len(e&A)!=3 or 10-len(A)>=2)
for r in range(4,8):
    m=r+1;E=[frozenset(c) for o in(0,m) for c in I.combinations(range(o,o+m),r)]+[frozenset(list(range(r-1))+[m])]
    for k in range(1,r-2):
        ok=all(len(e&A)!=r-2 and (len(e&A)!=r-1 or 2*m-len(A)>=2) for A,e in one_cross(2*m,E,r,k))
        br=any(True for _ in one_cross(2*m,E,r,k))
        print("general r,k",r,k,"family condition",ok,"bridged",br); assert ok and br
# end-to-end
def copy_with(G,f):
    """is there a copy of H0 in G (set of frozensets, f in G) using f?"""
    inc={}
    for g in G:
        for v in g: inc.setdefault(v,[]).append(g)
    def ext(order,i,phi,used):
        if i==len(order): return True
        e=order[i]; dom=[x for x in e if x in phi]; new=[x for x in e if x not in phi]
        im={phi[x] for x in dom}
        cand=inc.get(next(iter(im)),[]) if im else G
        for g in cand:
            if im<=g:
                rest=g-im
                if rest&used: continue
                for p in I.permutations(rest):
                    ph=dict(phi); ph.update(zip(new,p))
                    if ext(order,i+1,ph,used|rest): return True
        return False
    for h in H0:
        order=[h];cov=set(h);R=[e for e in H0 if e!=h]
        while R:
            e=max(R,key=lambda x:len(x&cov)); R.remove(e);order.append(e);cov|=e
        for p in I.permutations(f):
            if ext(order,1,dict(zip(h,p)),set(f)): return True
    return False
def comp_ok(G,n):
    S=set(next(iter(G)))
    while True:
        T=S.union(*[e for e in G if e&S])
        if T==S: return len(S)==n
        S=T
if __name__=="__main__":
    assert copy_with(set(H0),H0[3])
    random.seed(1);tot=0
    for n in (10,11):
        for t in range(12):
            al=[frozenset(c) for c in I.combinations(range(n),4)];random.shuffle(al)
            if t%3:  # try hard to build a disconnected maximal graph: first all edges inside two parts
                a=random.randint(4,n-1);al.sort(key=lambda e:len([x for x in e if x<a]) not in(0,4))
            G=set()
            for f in al:
                G.add(f)
                if copy_with(G,f): G.discard(f)
            assert comp_ok(G,n),(n,sorted(map(sorted,G)))
            tot+=1
    print("edge-maximal graphs built and found 1-tight:",tot)
