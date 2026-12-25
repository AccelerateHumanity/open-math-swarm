from math import exp, log
# fast check: for each v in 1..n find the explicit witness pair, verify membership & difference
for m in [7, 20, 37, 60]:
    n = m**4; k = m*m
    Sset = set(i*k+1 for i in range(1,k+1)); Tset = set(range(1,k+1))
    ok = True
    for v in range(1, n+1):
        q, r = divmod(v-1, k)
        s = (q+1)*k+1; t = k-r
        if not (s in Sset and t in Tset and s-t == v and t < s):
            ok = False; print("FAIL", m, v); break
    print("m",m,"n",n,"every v in 1..n is a positive difference:",ok,
          "|S|=|T|=",k,"= n^(1/2):", k==round(n**0.5), "max elt", max(Sset), "<= exp(n^(1/4))?", max(Sset) <= exp(m) if m<700 else None)
# height threshold
m=1
while m**4+1 > exp(m): m+=1
print("m^4+1 <= exp(m) first holds at m =", m, "; Lean uses m >= 6250 (valid, generous)")
