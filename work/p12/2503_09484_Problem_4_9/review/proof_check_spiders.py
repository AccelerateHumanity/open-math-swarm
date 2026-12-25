"""CPET spiders with four legs (all legs >= 1), odd n <= 21, and their coefficient."""
import io, contextlib
with contextlib.redirect_stdout(io.StringIO()):
    from proof_check import types, parts, formula
for n in range(5,22,2):
    N=sum(1 for _ in parts(n))
    for L in parts(n-1):
        if len(L)!=4: continue
        E=[];k=1
        for l in L:
            p=0
            for _ in range(l): E.append((p,k)); p=k; k+=1
        if len(types(n,E))==N: print(n,L,formula(n,E)[0])
