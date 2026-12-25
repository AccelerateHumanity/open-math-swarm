# (1) B(2,n) = A(2,n,1)/(n-1)! from the paper's definition (transitive commuting pairs) equals sigma(n), n<=6
# (2) mu and the averages of the summand exactly as in the Lean Statement
from itertools import permutations
from math import factorial, log, pi, fsum
def sigma(n): return sum(d for d in range(1,n+1) if n%d==0)
for n in range(1,7):
    P=list(permutations(range(n))); c=0
    for p in P:
        for q in P:
            if all(p[q[i]]==q[p[i]] for i in range(n)):
                seen={0}; st=[0]
                while st:
                    x=st.pop()
                    for y in (p[x],q[x]):
                        if y not in seen: seen.add(y); st.append(y)
                c+= len(seen)==n
    assert c==sigma(n)*factorial(n-1),(n,c)
    print("n",n,"A(2,n,1)",c,"B(2,n)",c//factorial(n-1),"sigma",sigma(n))
g=0.5772156649015329; z=pi*pi/6
print("mu",g/2+log(24*z)/4-z/2)
K=10**6; s=[0]*(K+1)
for d in range(1,K+1):
    for m in range(d,K+1,d): s[m]+=d
T=0.0; D=[]
for M in range(1,K+1):
    T+=s[M]/M; D.append(T-z*M+0.5*log(M))
    if M in (1,10,100,10**4,10**5,10**6): print(M, fsum(D)/M)
