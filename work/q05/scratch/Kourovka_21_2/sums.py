# For r=any prime (0 = none excluded): largest m<=L that is not a sum of distinct odd primes != r
from sympy import primerange
L=600; ps=list(primerange(3,L+1))
worst={}
for r in [0]+ps:
    b=1
    for p in ps:
        if p!=r:b|=b<<p
    bad=[m for m in range(1,L+1) if not b>>m&1]
    worst[r]=bad[-1]
    if r<40 or bad[-1]>worst[0]:print(r,bad)
print(max(worst.values()))
# two primes in (m/2, m-M0]
M0=max(worst.values())+1
print("M0",M0,[m for m in range(1,100000 if 0 else 5000) if len([1 for p in ps if m/2<p<=m-M0])<2 and m<600][-3:])
