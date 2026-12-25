import numpy as np,subprocess,time,sys
tmp='/root/lab/tmp/';start=int(sys.argv[1]);CAP=float(sys.argv[2]);rounds=int(sys.argv[3])
H=np.fromfile(tmp+'H6o.bin',dtype=np.uint64);K=len(H);sizes=[int(l.split()[1]) for l in open(tmp+'meta6o.txt')];nb=len(sizes);off=np.cumsum([0]+[s*s for s in sizes])
d=np.zeros(K)
for t in range(20): d+=((H>>np.uint64(3*t))&np.uint64(3))!=0
d/=20
act=set(np.argsort(np.fromfile(tmp+'lift6o.bin'),kind='stable')[:start].tolist())
for rd in range(rounds):
    t0=time.time();A=sorted(act);n=len(A);m=n+1;np.array(A,dtype=np.int64).tofile(tmp+'acto.bin')
    subprocess.run([tmp+'flag6o',tmp+'H6o.bin',tmp+'reco.bin',tmp+'meta6o_.txt',tmp+'acto.bin'],check=True,capture_output=True)
    rec=np.fromfile(tmp+'reco.bin',dtype=np.dtype([('h','<i4'),('b','<i4'),('i','<i4'),('j','<i4'),('w','<f8')]));pos={h:q+1 for q,h in enumerate(A)}
    with open(tmp+'co.dat-s','w') as f:
        f.write(f"{m}\n{nb+1}\n{' '.join(map(str,sizes))} -{n+3}\n"+' '.join(map(repr,d[A].tolist()))+f" {CAP}\n0 {nb+1} {n+1} {n+1} 1.0\n0 {nb+1} {n+2} {n+2} -1.0\n")
        f.write(''.join(f"{pos[h]} {b+1} {i+1} {j+1} {w!r}\n" for h,b,i,j,w in rec.tolist()))
        for q in range(n): f.write(f"{q+1} {nb+1} {q+1} {q+1} 1.0\n{q+1} {nb+1} {n+1} {n+1} 1.0\n{q+1} {nb+1} {n+2} {n+2} -1.0\n")
        for b,s in enumerate(sizes): f.write(''.join(f"{m} {b+1} {i+1} {i+1} 1.0\n" for i in range(s)))
        f.write(f"{m} {nb+1} {n+3} {n+3} 1.0\n")
    o=subprocess.run(['csdp','co.dat-s','co.sol'],cwd=tmp,capture_output=True,text=True).stdout
    Q=np.zeros(off[-1]);lam=0;cs=0
    with open(tmp+'co.sol') as f:
        f.readline()
        for l in f:
            if l[0]!='2': continue
            _,b,i,j,v=l.split();b=int(b)-1;i=int(i)-1;j=int(j)-1;v=float(v)
            if b<nb: Q[off[b]+min(i,j)*sizes[b]+max(i,j)]=v
            elif i==n: lam+=v
            elif i==n+1: lam-=v
            elif i==n+2: cs=v
    Q.tofile(tmp+'Qo.bin');t1=time.time()
    subprocess.run([tmp+'flag6o',tmp+'H6o.bin',tmp+'junk.bin',tmp+'meta6o.txt','-',tmp+'Qo.bin',tmp+'valo.bin'],check=True,capture_output=True)
    val=np.fromfile(tmp+'valo.bin');viol=np.nonzero(val<lam-1e-6)[0]
    print(rd,'act',n,'lam',round(lam,6),'true',round(val.min(),6),'viol',len(viol),'cap',round(cs,2),'t',round(t1-t0),round(time.time()-t0),[l for l in o.splitlines() if 'SDP' in l or 'fail' in l][-1:],flush=True)
    if len(viol)==0: break
    act|=set(viol[np.argsort(val[viol])][:1200].tolist())
