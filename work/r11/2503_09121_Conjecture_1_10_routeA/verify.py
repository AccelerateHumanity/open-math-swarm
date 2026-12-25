# Independent check of the counterexample to Conjecture 1.10 (Delta = 3): bound 22, actual size 21.
D=3
A={0,18}|set(range(2,9))|set(range(11,17)); B=set(range(15))
S={0,1,2,3,9,10,23,24,29,30,31,32}
R={(a,b) for a in A for b in B if a+b in S}
sums={a+b for a in A for b in B if (a,b) not in R}
deg=[sum((a,b) in R for a in A) for b in sorted(B)]
print(len(A),len(B),"degrees",deg,"size",len(sums),"conjectured bound",len(A)+len(B)-1-5*D//2)
print(sorted(sums))
assert max(deg)<=D and len(B)<=len(A) and len(sums)<len(A)+len(B)-1-5*D//2
