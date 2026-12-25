# first test the relaxation where every hull vertex gets a fresh copy between consecutive slots; then the real count
from s14split import *
def full(job):
    R,seg,slots,_,info=job;K=len(slots)-2
    HV=[info[2].index(c) for c in info[2]];N='XYZABCDEF';hv=[N.index(c) for c in info[2]]
    ex=tuple((p,k) for k in range(1,K+2) for p in hv)
    r=work((R,seg,slots,ex,info));return r[0],r[1],job
if __name__=="__main__":
    K,total,TIE=map(int,sys.argv[1:4]);J=list(jobs(K,total,TIE,0));print("jobs",len(J),flush=True);t0=time.time();ok=[]
    with Pool(4) as p:
        for n,(f,z,job) in enumerate(p.imap_unordered(full,J,chunksize=4)):
            if f<1e-6: ok.append((z,job)); print("RELAX OK",z,job[4],flush=True)
            if n%1000==0: print(n,time.time()-t0,flush=True)
    pickle.dump(ok,open("relaxsp_%d_%d_%d.pkl"%(K,total,TIE),"wb"));print("done",len(ok),"of",len(J))
