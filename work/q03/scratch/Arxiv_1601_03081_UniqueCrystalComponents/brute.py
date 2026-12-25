# brute force from the definition for n < L, compare with chain classification
L=3*10**6
br={}
for a in range(3,int(L**0.5)+2,2):
    for b in range(a,L//a+1,2):
        n=a*b
        if n>=L: break
        if ((a+b)**2+(a*b+1)**2) % (2*(a+1)*(b+1))==0: br.setdefault(n,[]).append((a,b))
ch={}
for k in range(3,2000):
    a,b=1,k
    while True:
        a,b=b,(k-2)*b+2-a
        if b<=a: break
        n=(2*a-1)*(2*b-1)
        if n>=L: break
        ch.setdefault(n,[]).append((2*a-1,2*b-1))
print(len(br), br==ch, max(len(v) for v in br.values()))
