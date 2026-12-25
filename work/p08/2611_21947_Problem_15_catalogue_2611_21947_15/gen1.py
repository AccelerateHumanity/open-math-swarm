import sys
D=sys.argv[1]
T=[(0,0,0),(1,0,0),(0,1,0),(0,0,1),(0,1,1),(0,1,-1),(1,0,1),(1,0,-1),(1,1,0),(1,-1,0),(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
sg=[(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
def act(t,j):
    p=[a*b for a,b in zip(sg[j],t)]; return any(t) and (min(p)>=0 or max(p)<=0)
A=sum(1<<(4*r+j) for r in range(14) for j in range(4) if act(T[r],j))
C=sum(1<<(12*r+3*j+k) for r in range(14) for j in range(4) for k in range(3) if act(T[r],j) and T[r][k])
Z=sum(1<<(3*r+k) for r in range(1,14) for k in range(3) if T[r][k]==0)
P=sum(1<<(9*r+3*l+m) for r in range(14) for l in range(3) for m in range(3) if T[r][l]*T[r][m]==1)
N=sum(1<<(9*r+3*l+m) for r in range(14) for l in range(3) for m in range(3) if T[r][l]*T[r][m]==-1)
mask=[(C>>(12*r))&4095 for r in range(14)]
s=open(D+'/part1.tmpl').read()
for a,b in dict(ATAB=A,CTAB=C,ZTAB=Z,PTAB=P,NTAB=N,MASKS=', '.join(map(str,mask))).items(): s=s.replace(a,str(b))
sl=''
for r in range(14):
    sl+=f'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\nlemma slice{r} : slice {mask[r]} {r} = true := by decide +kernel\n'
s=s.replace('SLICES',sl)
open(D+'/part1.txt','w').write(s)
