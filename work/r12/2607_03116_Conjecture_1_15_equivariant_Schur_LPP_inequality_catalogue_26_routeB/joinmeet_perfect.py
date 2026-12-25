# Exhaustive check of the combinatorial table in Lemma 3 (writeup): e_i of u_{join,meet}-u_{C,C'}
import itertools
def norm(C,D): return frozenset([C,D]) if C!=D else (C,)
def jm(C,D):
    c,d=sorted(C),sorted(D)
    return frozenset(map(min,c,d)),frozenset(map(max,c,d))
def e(i,C): return frozenset(C-{i+1}|{i}) if i+1 in C and i not in C else None
def ei(i,C,D):
    r=[]
    if e(i,C) is not None: r.append((e(i,C),D))
    if e(i,D) is not None: r.append((C,e(i,D)))
    return r
bad=n_=0
for n in range(2,9):
  for m in range(1,n):
    S=[frozenset(c) for c in itertools.combinations(range(1,n+1),m)]
    for C,D in itertools.product(S,S):
      J,M=jm(C,D)
      for i in range(1,n):
        w=(i in C)+(i in D)-(i+1 in C)-(i+1 in D); n_+=1
        if w==-2:
          ok=norm(*jm(e(i,C),e(i,D)))==norm(e(i,J),e(i,M))
        else:
          a=ei(i,C,D); b=ei(i,J,M); assert len(a)<=1 and len(b)<=1
          ok = (not a) or (len(b)==1 and norm(*b[0])==norm(*jm(*a[0])))
        bad+=not ok
print('cases',n_,'failures',bad)
