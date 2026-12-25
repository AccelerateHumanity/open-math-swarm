"""Compare a literal transcription of the Lean definitions with independently
written textbook definitions, on all permutations of length 1..8, and evaluate
the Lean conclusion there by brute force."""
from itertools import permutations, combinations
def lean_avoids(p):
    m=len(p)
    return not any(p[a]<p[c]<p[b]<p[d] for a,b,c,d in combinations(range(m),4))
def lean_indec(p):
    m=len(p)
    return all(not all(p[i]<k for i in range(m) if i<k) for k in range(1,m))
def lean_inv(p):
    m=len(p); return [(i,j) for i in range(m) for j in range(m) if i<j and p[j]<p[i]]
def std(w):
    s=sorted(w); return tuple(s.index(x)+1 for x in w)
def paper_avoids(p):
    return all(std(w)!=(1,3,2,4) for w in combinations(p,4))
def paper_decomposable(p):   # p = direct sum of two nonempty permutations
    m=len(p)
    return any(set(p[:k])==set(range(k)) and set(p[k:])==set(range(k,m)) for k in range(1,m))
def connected(m,E):
    seen={0}; st=[0]; N=[[] for _ in range(m)]
    for i,j in E: N[i].append(j); N[j].append(i)
    while st:
        for y in N[st.pop()]:
            if y not in seen: seen.add(y); st.append(y)
    return len(seen)==m
for m in range(1,9):
    n=0; tight=0; mingam=None; two=0
    for p in permutations(range(m)):
        ind=lean_indec(p); E=lean_inv(p)
        assert ind==(not paper_decomposable(p))==connected(m,E)
        if m<=7 or ind:
            av=lean_avoids(p)
            if m<=7: assert av==paper_avoids(p)
        if not(ind and av): continue
        n+=1; g=len(E)-(m-1); assert g>=0
        mingam=g if mingam is None else min(g,mingam)
        def best(s): return min(sum(i not in T and j not in T for i,j in E) for T in combinations(range(m),s))
        b=best(min(3,m)); assert b<=g
        tight+= b==g
        two+= best(min(2,m))>g
    print(m,"hypotheses hold for",n,"min gamma",mingam,"| best leaves exactly gamma:",tight,"| two entries not enough:",two,flush=True)
