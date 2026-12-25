"""Compares mu from the defining recursion with the transfer formula of the write-up (up to the overall sign), on random
contingency tables, and evaluates the counterexamples."""
import sys, random
sys.argv=[sys.argv[0],"0","0"]+sys.argv[1:]
import closure as K, verify as V
def rows_to_words(d,BL):
    """columns (contents per value, largest first)"""
    vals=sorted(set(d),reverse=True); out=[]; s=0; rows=[]
    for l in BL: rows.append(d[s:s+l]); s+=l
    return [tuple(r.count(v) for r in rows) for v in vals]
def transfer(a,b,BL):
    K.R=R=len(BL); K.moves.cache_clear()
    A,B=rows_to_words(a,BL),rows_to_words(b,BL); W={((0,)*R,0):1}; D=(0,)*R
    for ca,cb in zip(A,B):
        for y in range(R):
            for _ in range(cb[y]): W=K.T(W,y)
        s=0; E=[]
        for i in range(R): s+=ca[i]-cb[i]; E.append(D[i]+s)
        D=tuple(E); W={k:c for k,c in W.items() if k[0]==D}
    return sum(W.values())
if __name__=="__main__":
    ex=[((5,6,3,3,2,4,5,1,2),(3,5,2,4,1,3,6,2,5),[1,2,2,1,2,1]),(V.a,V.b,V.BL)]
    for a,b,BL in ex:
        I=V.interval(a,b,BL); print(BL,a,b,"size",len(I),"recursion",V.mobius(I)[b],"transfer",transfer(a,b,BL),flush=True)
    random.seed(int(sys.argv[3])); n=0; nz=0
    for _ in range(int(sys.argv[4])):
        R=random.randint(2,6); BL=[random.randint(1,3) for _ in range(R)]; m=sum(BL)
        if m>9: continue
        q=random.randint(2,5); d=[random.randrange(q) for _ in range(m)]
        def dom(d):
            o=[];s=0
            for l in BL: o+=sorted(d[s:s+l],reverse=True); s+=l
            return tuple(o)
        a=dom(d); I=V.interval(a,dom(sorted(d)),BL) if V.leq(a,dom(sorted(d))) else []
        if not 3<=len(I)<=500: continue
        mu=V.mobius(I)
        for z in random.sample(sorted(mu),min(25,len(mu))):
            t=transfer(a,z,BL); n+=1; nz+=mu[z]!=0; assert abs(t)==abs(mu[z]),(BL,a,z,t,mu[z])
    print("random pairs compared:",n,"with mu nonzero:",nz,"no discrepancy")
