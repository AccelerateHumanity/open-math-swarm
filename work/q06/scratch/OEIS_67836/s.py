import gmpy2
P=1;terms=[]
for n in range(300):
    q=gmpy2.next_prime(P+1); t=int(q-P); terms.append(t); P*=t
print(terms)
s=set(terms)
import sympy
print("missing primes<300:",[p for p in sympy.primerange(2,300) if p not in s])
print("nonprime terms:",[t for t in terms if not sympy.isprime(t)])
