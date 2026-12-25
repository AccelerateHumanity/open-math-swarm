import sys
exec(open('mixed.py').read().split('def stab')[0])
def single(S):
    return all(((x+y)%e in S) or (((x-y)%e in S) and ((y-x)%e in S)) for x in S for y in S)
def pair(Cs,Rs):
    return all( (((c+r)%e in Cs) and ((c+r)%e in Rs)) or (((c-r)%e in Cs) and ((r-c)%e in Rs)) for c in Cs for r in Rs)
cnt={}
for Cs,Rs in sols:
    nR=frozenset(neg(x) for x in Rs); nC=frozenset(neg(x) for x in Cs)
    for name,S in [('C',Cs),('CnR',Cs&Rs),('CuR',Cs|Rs),('Cn-R',Cs&nR),('W',Cs|nC)]:
        cnt.setdefault(name,[0,0]); cnt[name][single(S)]+=1
    for name,(X,Y) in [('(CnR,R)',(Cs&Rs,Rs)),('(C,CnR)',(Cs,Cs&Rs)),('(CnR,CnR)',(Cs&Rs,Cs&Rs)),('(C,W)',(Cs,Cs|nC))]:
        cnt.setdefault(name,[0,0]); cnt[name][pair(X,Y)]+=1
print(e,cnt)
