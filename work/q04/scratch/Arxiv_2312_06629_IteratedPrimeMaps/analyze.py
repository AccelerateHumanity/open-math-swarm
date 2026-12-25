import sys,re
first={}; best=(0,0); nl={}
for line in open(sys.argv[1]):
    a,b=line.split('|'); t=a.split(); k=int(t[1]); n=int(b.split('=')[1].split()[0]); nl[k]=n
    if n>best[0]: best=(n,k); print("new max loops",n,"at k",k)
    for c in t[2:]:
        L,m=map(int,c.split(':'))
        if L not in first: first[L]=(k,m)
mx=1
while mx+1 in first: mx+=1
print("all l in 2..%d occur"%mx)
print(sorted((L,first[L]) for L in first if L<=200))
missing=[L for L in range(2,max(first)+1) if L not in first]; print("missing up to max:",missing[:50],"max L",max(first))
