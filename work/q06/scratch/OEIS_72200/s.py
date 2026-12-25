import gmpy2,sys
N=int(sys.argv[1])
f=gmpy2.mpz(1);hits=[];mn={}
for k in range(1,N+1):
    f*=k
    if k<400 or k%1==0:
        c=gmpy2.digits(f).count('6') if k<3000 or True else 0
        if c not in mn: mn[c]=k
        if c==24: hits.append(k)
print("hits",hits[:10]); print(sorted((c,k) for c,k in mn.items() if c<=40))
