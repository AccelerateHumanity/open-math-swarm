import numpy as np,sys,subprocess,time,os
pre=sys.argv[1]; start=int(sys.argv[2]); addn=int(sys.argv[3]); rounds=int(sys.argv[4]); CAP=float(sys.argv[5]) if len(sys.argv)>5 else 300.
tmp='/root/lab/tmp/'
H=np.fromfile(tmp+f'H{pre}.bin',dtype=np.uint64); K=len(H)
rec=np.fromfile(tmp+f'rec{pre}.bin',dtype=np.dtype([('h','<i4'),('b','<i4'),('i','<i4'),('j','<i4'),('w','<f8')]))
sizes=[int(l.split()[1]) for l in open(tmp+f'meta{pre}.txt')]; nb=len(sizes); off=np.cumsum([0]+[s*s for s in sizes])
d=np.zeros(K)
for t in range(20): d+=((H>>np.uint64(2*t))&np.uint64(3))!=0
d/=20; ptr=np.searchsorted(rec['h'],np.arange(K+1))
mult=np.where(rec['i']==rec['j'],1.,2.)*rec['w']; lin=off[rec['b']]+rec['i'].astype(np.int64)*np.array(sizes)[rec['b']]+rec['j']
rng=np.random.default_rng(0); sf=tmp+f'act{pre}.npy'
if os.path.exists(sf): act=set(np.load(sf).tolist())
else: act=set(rng.choice(K,min(start,K),replace=False).tolist())|set(np.argsort(d,kind='stable')[:start//2].tolist())
for rd in range(rounds):
    t0=time.time(); A=sorted(act); m=len(A)+1
    with open(tmp+f'cp{pre}.dat-s','w') as f:
        n=len(A)
        f.write(f"{m}\n{nb+1}\n{' '.join(map(str,sizes))} -{n+3}\n"+' '.join(map(repr,d[A].tolist()))+f" {CAP}\n0 {nb+1} {n+1} {n+1} 1.0\n0 {nb+1} {n+2} {n+2} -1.0\n")
        for q,h in enumerate(A):
            r=rec[ptr[h]:ptr[h+1]]
            f.write(''.join(f"{q+1} {b+1} {i+1} {j+1} {w!r}\n" for _,b,i,j,w in r.tolist())+f"{q+1} {nb+1} {q+1} {q+1} 1.0\n{q+1} {nb+1} {n+1} {n+1} 1.0\n{q+1} {nb+1} {n+2} {n+2} -1.0\n")
        for b,s in enumerate(sizes): f.write(''.join(f"{m} {b+1} {i+1} {i+1} 1.0\n" for i in range(s)))
        f.write(f"{m} {nb+1} {n+3} {n+3} 1.0\n")
    open(tmp+'param.csdp','w').write("axtol=1.0e-7\natytol=1.0e-7\nobjtol=1.0e-6\npinftol=1.0e8\ndinftol=1.0e8\nmaxiter=80\nminstepfrac=0.90\nmaxstepfrac=0.97\nminstepp=1.0e-8\nminstepd=1.0e-8\nusexzgap=1\ntweakgap=0\naffine=0\nprintlevel=1\nperturbobj=1\nfastmode=0\n")
    o=subprocess.run(['csdp',f'cp{pre}.dat-s',f'cp{pre}.sol'],cwd=tmp,capture_output=True,text=True).stdout
    obj=[l for l in o.splitlines() if 'objective value' in l]; 
    Q=np.zeros(off[-1]); y=None; lam=0; capsl=0
    with open(tmp+f'cp{pre}.sol') as f:
        y=np.array(f.readline().split(),float)
        for l in f:
            if l[0]!='2': continue
            _,b,i,j,v=l.split(); b=int(b)-1;i=int(i)-1;j=int(j)-1;v=float(v)
            if b<nb: Q[off[b]+min(i,j)*sizes[b]+max(i,j)]=v
            elif i==len(A): lam+=v
            elif i==len(A)+1: lam-=v
            elif i==len(A)+2: capsl=v
    val=d-np.bincount(rec['h'],weights=mult*Q[lin],minlength=K)
    viol=np.nonzero(val<lam-1e-6)[0]; lo=val.min(); 
    sl=dict(zip(A,(val[A]-lam)))
    print(rd,'act',len(A),'lam',round(lam,6),'true lower bound',round(lo,6),'viol',len(viol),'capslack',round(capsl,2),'t',round(time.time()-t0),obj[0][-15:] if obj else o[-200:],flush=True)
    np.save(tmp+f'Q{pre}.npy',Q); np.save(tmp+f'y{pre}.npy',y[:-1]); np.save(tmp+f'A{pre}.npy',np.array(A))
    if len(viol)==0: break
    if len(A)>7000: act={h for h in A if sl[h]<2e-2}
    act|=set(viol[np.argsort(val[viol])][:addn].tolist()); np.save(sf,np.array(sorted(act)))
