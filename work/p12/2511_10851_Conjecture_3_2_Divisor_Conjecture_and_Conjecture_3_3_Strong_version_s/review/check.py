from math import exp, log
# exact check of the construction for small m (structure), and the height inequality symbolically
for m in [1,2,3,5,10,37]:
    n = m**4
    S = [i*m*m+1 for i in range(1,m*m+1)]
    T = list(range(1,m*m+1))
    D = set(s-t for s in S for t in T if s-t>0)
    allpos = all(s-t>0 for s in S for t in T)
    covers = all(any(a % i == 0 for a in D) for i in range(1,n+1))
    contains = set(range(1,n+1)) <= D
    print(m, n, "|S|",len(S),"|T|",len(T), "m^2",m*m, "allpos",allpos,
          "contains 1..n",contains, "divprop",covers, "max",max(S))
# height: m^4+1 <= exp(m) for m>=6250?  check where it first holds and the 3125 argument
m=1
while m**4+1 > exp(min(m,700)) and m<100:
    m+=1
print("m^4+1 <= exp(m) first holds at m =", m)
# verify chain for m=6250: exp(m) >= (m/5+1)^5 >= m^5/3125 >= 2 m^4 >= m^4+1
for m in [6250, 10000, 123456]:
    print(m, "m^5/3125 >= 2*m^4:", m**5/3125 >= 2*m**4, " (m/5+1)^5>=m^5/3125:", (m/5+1)**5 >= m**5/3125)
# log-scale: log(m^4+1) <= m for m>=6250
for m in [6250, 6251, 100000]:
    print(m, "log(m^4+1) =", log(m**4+1), "<= m:", log(m**4+1)<=m)
