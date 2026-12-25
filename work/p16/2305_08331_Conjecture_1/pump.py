# Find a context X -> X of weight 0 for 3L-2n (slope 2/3 attained), and output explicit trees.
src=open('slope.py').read().split("def run(")[0]; exec(src)
f={('T',leaf):(1,'.')}
ch=True
while ch:
    ch=False
    def up(k,v,s):
        global ch
        if k not in f or v>f[k][0]: f[k]=(v,s); ch=True
    for x,y in init:
        if x in f: up(y,f[x][0]-2,f[x][1])
    for a,b,y in trans:
        if a in f and b in f: up(y,f[a][0]+f[b][0],f[a][1]+f[b][1])
    for x,y in fin:
        if x in f: up(y,f[x][0],'('+f[x][1]+')')
print('fixpoint, all states:',len(f),'max over closing 3L-2n =',max(f[P][0] for P in closing))
# tight edges: slack = f[y]-(...)>=0 ; zero-slack cycles are weight-0 pumps
E={}
for x,y in init:
    if f[y][0]==f[x][0]-2: E.setdefault(x,[]).append((y,'',''))
for x,y in fin:
    if f[y][0]==f[x][0]: E.setdefault(x,[]).append((y,'(',')'))
for a,b,y in trans:
    if f[y][0]==f[a][0]+f[b][0]:
        E.setdefault(a,[]).append((y,'',f[b][1])); E.setdefault(b,[]).append((y,f[a][1],''))
best=None
for X in Tn:
    d={X:('','')}; q=deque([X]); hit=None
    while q and not hit:
        u=q.popleft()
        for y,l,r in E.get(u,[]):
            c=(l+d[u][0],d[u][1]+r)
            if y==X: hit=c;break
            if y not in d: d[y]=c;q.append(y)
    if hit:
        k=(hit[0]+hit[1]).count('.')
        if best is None or k<best[0]: best=(k,X,hit); print('pump',X[1],hit,'leaves',k,'inner',hit[0].count('('),'+',hit[1].count('('),'seed',f[X],flush=True)
if not best: print('no zero pump: slope < 2/3')
