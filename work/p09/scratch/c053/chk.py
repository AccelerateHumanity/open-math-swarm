from radio import solve
for n in (9,10,11,23,30):
    r=solve(4,1,13,n,True,20); f=[x[0] for x in r]
    ok=all(abs(f[a]-f[b])>=5-min((a-b)%n,(b-a)%n) for a in range(n) for b in range(a))
    print(n,f,ok)
