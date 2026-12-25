from s14 import *
import s14
N9='XYZABCDEF'
def adj(slots,k,T): return [x for x in slots]
def ex_all(info,K): return tuple((p,k) for k in range(1,K+2) for p in [N9.index(c) for c in info[2]])
def w3(job):
    R,seg,slots,_,info=job;ex=ex_all(info,3);best=(1e9,None)
    for z in I.product((-2.,0.2,2.0),repeat=2):
        f,x=infeas(R,seg,slots,thetas(z),ex)
        if f<best[0]: best=(f,z)
        if f<1e-7: break
    if 1e-7<best[0]<6:
        r=minimize(lambda z:infeas(R,seg,slots,thetas(np.clip(z,-6,3)),ex)[0],best[1],method='Nelder-Mead',options=dict(maxfev=45,xatol=1e-3,fatol=1e-6))
        if r.fun<best[0]: best=(r.fun,tuple(np.clip(r.x,-6,3)))
    if best[0]>1e-6: return best[0],None,None,job
    best2=(1e9,None)
    for z in I.product((-2.,-.6,0.2,1,2.0),repeat=2):
        f,x=infeas(R,seg,slots,thetas(z),())
        if f<best2[0]: best2=(f,z)
    if best2[0]>1e-7:
        r=minimize(lambda z:infeas(R,seg,slots,thetas(np.clip(z,-6,3)),())[0],best2[1],method='Nelder-Mead',options=dict(maxfev=150,xatol=1e-4,fatol=1e-7))
        if r.fun<best2[0]: best2=(r.fun,tuple(np.clip(r.x,-6,3)))
    return best[0],best[1],best2,job
if __name__=="__main__":
    J=list(jobs(3,14,1,0));print("jobs",len(J),flush=True);t0=time.time();ok=[]
    import random;random.Random(0).shuffle(J)
    with Pool(4) as p:
        for n,(f,z,b2,job) in enumerate(p.imap_unordered(w3,J,chunksize=4)):
            ok.append((f,z,b2,job))
            if b2: print("RELAX-OK",b2,job[4],"***14***" if b2[0]<1e-6 else "",flush=True)
            if n%500==0: print(n,round(time.time()-t0),flush=True)
    pickle.dump(ok,open("relax3.pkl","wb"));print("done")
