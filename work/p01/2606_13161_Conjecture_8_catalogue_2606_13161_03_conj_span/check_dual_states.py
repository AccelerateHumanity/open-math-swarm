# 2606.13161: (a) local search for prime torus projections with many straight-ahead components (Conj 5)
# (b) check |circles(t)|+|circles(not t)| <= N and gamma(t)+gamma(not t) <= N for every smoothing (implies Conj 8 span<=4N)
import random,sys,itertools
def cycles(p):
    seen=[0]*len(p);c=0
    for i in range(len(p)):
        if not seen[i]:
            c+=1;j=i
            while not seen[j]: seen[j]=1;j=p[j]
    return c
def info(al,N):
    H=4*N; sg=[(h//4)*4+(h%4+1)%4 for h in range(H)]
    phi=[al[sg[h]] for h in range(H)]  # face perm (right action: sigma then alpha)
    return sg,phi
def valid(al,N):
    H=4*N; sg,phi=info(al,N)
    if any(al[h]//4==h//4 for h in range(H)): return False
    if cycles(phi)!=N: return False
    if any(phi[h]==h for h in range(H)): return False
    # connectivity
    seen={0};st=[0]
    while st:
        h=st.pop()
        for g in (al[h],sg[h]):
            if g not in seen: seen.add(g);st.append(g)
    return len(seen)==H
def comps(al,N):
    rho=[al[(h//4)*4+(h%4+2)%4] for h in range(4*N)]
    return cycles(rho)//2
def two_cut(al,N):
    E=[(h//4,al[h]//4) for h in range(4*N) if h<al[h]]
    for i,j in itertools.combinations(range(len(E)),2):
        adj={v:[] for v in range(N)}
        for k,(u,v) in enumerate(E):
            if k!=i and k!=j: adj[u].append(v);adj[v].append(u)
        seen={0};st=[0]
        while st:
            u=st.pop()
            for v in adj[u]:
                if v not in seen: seen.add(v);st.append(v)
        if len(seen)<N: return True
    return False
def rand_move(al):
    al=al[:]; H=len(al)
    a=random.randrange(H); b=random.randrange(H)
    if a==b or al[a]==b: return al
    c,d=al[a],al[b]
    if random.random()<.5: al[a],al[b],al[c],al[d]=b,a,d,c
    else: al[a],al[d],al[c],al[b]=d,a,b,c
    return al
def search(N,iters):
    best=0;H=4*N
    while True:
        p=list(range(H));random.shuffle(p);al=[0]*H
        for i in range(0,H,2): al[p[i]]=p[i+1];al[p[i+1]]=p[i]
        if valid(al,N): break
    cur=comps(al,N)
    for it in range(iters):
        nb=rand_move(al)
        if not valid(nb,N): continue
        c=comps(nb,N)
        if c>=cur or random.random()<0.05:
            al,cur=nb,c
            if c>best and not two_cut(al,N):
                best=c
    return best
# (b)
def circles_state(al,N,t,sg,phi,faces):
    # smoothing at vertex v: pair darts (0,1),(2,3) if t=0 else (1,2),(3,0)
    H=4*N; tau=[0]*H
    for h in range(H):
        v,k=divmod(h,4)
        if t[v]==0: tau[h]=v*4+(k^1)
        else: tau[h]=v*4+((k+1)%4 if k%2==1 else (k-1)%4)
    # state circles: components of graph with alpha-pairs and tau-pairs
    seen=[0]*H; circ=[]
    for h in range(H):
        if not seen[h]:
            cyc=[];j=h;use_al=True
            while True:
                seen[j]=1; cyc.append(j)
                j=al[j] if use_al else tau[j]; use_al=not use_al
                if j==h and use_al: break
            circ.append(cyc)
    # contractible test: edge vector mod 2 in span of face boundaries
    eid={};E=0
    for h in range(H):
        if h<al[h]: eid[h]=eid[al[h]]=E;E+=1
    basis={}
    for f in faces:
        vec=0
        for h in f: vec^=1<<eid[h]
        while vec:
            p=vec.bit_length()-1
            if p in basis: vec^=basis[p]
            else: basis[p]=vec;break
    g=0
    for cyc in circ:
        vec=0
        for i in range(0,len(cyc),2): vec^=1<<eid[cyc[i]]
        while vec:
            p=vec.bit_length()-1
            if p in basis: vec^=basis[p]
            else: break
        if vec==0: g+=1
    return len(circ),g
mode=sys.argv[1]
if mode=='a':
    for N in range(5,14):
        b=max(search(N,int(sys.argv[2])) for _ in range(int(sys.argv[3])))
        print(N,"best c found",b,"conj",N//2+2,"<<<" if b>N//2+2 else "",flush=True)
else:
    worst=-99;worstg=-99
    for N in range(2,9):
        for trial in range(int(sys.argv[2])):
            H=4*N
            while True:
                p=list(range(H));random.shuffle(p);al=[0]*H
                for i in range(0,H,2): al[p[i]]=p[i+1];al[p[i+1]]=p[i]
                if valid(al,N): break
            sg,phi=info(al,N)
            seen=[0]*H;faces=[]
            for h in range(H):
                if not seen[h]:
                    f=[];j=h
                    while not seen[j]: seen[j]=1;f.append(j);j=phi[j]
                    faces.append(f)
            for t in itertools.product((0,1),repeat=N):
                if t[0]==1: continue
                a,ga=circles_state(al,N,t,sg,phi,faces); b,gb=circles_state(al,N,[1-x for x in t],sg,phi,faces)
                worst=max(worst,a+b-N); worstg=max(worstg,ga+gb-N)
        print(N,"max(|sA|+|sB|-N)",worst,"max(gA+gB-N)",worstg,flush=True)
