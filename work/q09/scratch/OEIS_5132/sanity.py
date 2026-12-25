# smallest values not hit in the first N terms, following the Lean recurrence
N=10**7
seen=bytearray(12*N); seen[0]=1; a=0; first=[0]
for n in range(1,N+1):
    b=a-n
    a = b if n<a and not seen[b] else a+n
    if a>=len(seen): seen.extend(bytes(a-len(seen)+N))
    seen[a]=1
    if n<=24: first.append(a)
print(first)
m=[];i=0
while len(m)<8:
    if not seen[i]: m.append(i)
    i+=1
print("missing after",N,m)
