import itertools,sys
def costas(f):
    n=len(f); s=set()
    for i in range(n):
        for j in range(i+1,n):
            v=(j-i,f[j]-f[i])
            if v in s: return False
            s.add(v)
    return True
for n in range(1,10):
    c=0
    for f in itertools.permutations(range(n)):
        if all(costas([f[(i+s)%n] for i in range(n)]) for s in range(n)): c+=1
    print(n,c)
