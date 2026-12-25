import re,glob,math
def groups(n,m=None):
    if n==1: yield []; return
    for d in range(2,n+1):
        if n%d==0 and (m is None or m%d==0):
            for g in groups(n//d,d): yield g+[d]
L=" ".join(open(f).read() for f in glob.glob('r*.txt'))
res={}
for m in re.finditer(r'(\d+(?:x\d+)*) n=(\d+) k=(\d+) (FOUND|none)',L): res[(m[1],int(m[3]))]=m[4]
S=dict(re.findall(r'n=(\d+) groups=\d+ kE=\d+ erdos=OK Ol\(C_n\)=(\d+) subocz=OK',open('summary_2_128.txt').read()))
print(len(S)); bad=[];od=[];tot=0
for n in range(2,129):
    o=int(S[str(n)]); k=math.isqrt(2*n-1)+1
    sel=math.isqrt(2*n-3)+1
    if n%2==0 and o!=sel: print('even mismatch',n)
    if res.get((str(n),o-1))!='FOUND': bad.append((n,'low'))
    for g in groups(n):
        tot+=1; s='x'.join(map(str,g)); 
        if res.get((s,k))!='none': bad.append((s,k))
        if o<k and res.get((s,o))!='none': bad.append((s,o))
    if n%2 and o<k: od.append((n,o,k,len(list(groups(n)))))
print(tot,bad,od)
