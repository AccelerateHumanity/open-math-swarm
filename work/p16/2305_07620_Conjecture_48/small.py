from verify import prod, mul
for e in ({4:3,8:2,9:3,25:1,30:1},{4:5,8:1,9:3,25:1,30:1},{4:8,9:5,20:1,30:1}):
    f=prod(e); m=len(f)//2
    print(e,"deg",len(f)-1,f[:m+1],"unimodal",f==f[::-1] and min(f)>=0 and all(f[i]<=f[i+1] for i in range(m)))
    g=[1]
    for k in range(1,16):
        g=mul(g,f)
        if min(g)>0 and all(g[i]**2>=g[i-1]*g[i+1] for i in range(1,len(g)-1)):
            print("  first log-concave power",k,"degree",len(g)-1); break
