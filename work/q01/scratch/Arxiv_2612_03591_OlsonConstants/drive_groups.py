def groups(n,m=None):
    # invariant factor lists d1|d2|...|dr (all >1), product n
    if n==1: yield []; return
    for d in range(2,n+1):
        if n%d==0 and (m is None or m%d==0):
            for g in groups(n//d,d): yield g+[d]
