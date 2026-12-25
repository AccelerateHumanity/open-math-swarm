# Direct brute-force evaluation of S_3^(3)(n) and a numerical check of Conjecture 4.2.
from math import factorial as f
from fractions import Fraction as F
from decimal import Decimal as Dm, getcontext
getcontext().prec = 60
N = 60
def a(n):
    return sum((f(n)//(f(i)*f(j)*f(n-i-j)))**3 for i in range(n+1) for j in range(n-i+1))
s = [a(n) for n in range(N+2)]
print(s[:8])
r = [F(s[n+1], s[n]) for n in range(N+1)]
print("ratio strictly increasing:", all(x < y for x, y in zip(r, r[1:])), "last", float(r[-1]))
root = lambda n: (Dm(s[n]).ln()/n).exp()
q = [root(n+1)/root(n) for n in range(1, N+1)]
print("root ratio strictly decreasing from n=1:", all(x > y for x, y in zip(q, q[1:])), "first", [str(x)[:12] for x in q[:4]], "last", str(q[-1])[:12])
print("Lean junk value at n=0 (excluded):", s[1], "/ 1 =", s[1])
