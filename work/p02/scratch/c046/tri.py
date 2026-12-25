for j in range(2,8):
    m=3**j
    tri={a*(a+1)//2 % m for a in range(2*m)}
    prods={x*y%m for x in tri for y in tri}
    sq={c*c%m for c in range(m)}
    bad=[n for n in range(m) if all((t+n)%m not in sq for t in prods)]
    print(j,len(bad),bad[:20])
