# Conj 4.7 of 2607.06817: R_ref(Palt_a, Cmon_b)=floor((a-1)(b-1/2)); compact SAT encoding. args: a b n  [ord]
import sys,time
from pysat.solvers import Solver
def build(a,b,n,both=True):
    cnt=[0]; cl=[]
    def new(): cnt[0]+=1; return cnt[0]
    R={(i,j):new() for i in range(n) for j in range(i+1,n)}
    # A[k]: red nested path with k edges, outer edge (i,j), next edge keeps i ; B: keeps j. QA prefix over j' <=j of B_k(i,j'); QB over i'>=i of A_k(i',j)
    A={k:{e:new() for e in R} for k in range(1,a)}; B={k:{e:new() for e in R} for k in range(1,a)}
    QA={k:{e:new() for e in R} for k in range(1,a)}; QB={k:{e:new() for e in R} for k in range(1,a)}
    for e in R:
        i,j=e
        cl+=[[-R[e],A[1][e]],[-R[e],B[1][e]]]
        for k in range(1,a):
            cl.append([-B[k][e],QA[k][e]]); cl.append([-A[k][e],QB[k][e]])
            if j-1>i: cl.append([-QA[k][i,j-1],QA[k][e]]); cl.append([-QB[k][i+1,j],QB[k][e]])
            if k+1<a and j-1>i:
                cl.append([-R[e],-QA[k][i,j-1],A[k+1][e]]); cl.append([-R[e],-QB[k][i+1,j],B[k+1][e]])
        cl.append([-A[a-1][e]]); 
        if both: cl.append([-B[a-1][e]])
    for u in range(n):
        P={(v,k):new() for v in range(u+1,n) for k in range(1,b)}
        for v in range(u+1,n):
            cl.append([R[u,v],P[v,1]])
            cl.append([-P[v,b-1],R[u,v]])
            for w in range(v+1,n):
                for k in range(1,b-1): cl.append([-P[v,k],R[v,w],P[w,k+1]])
    return R,cl
if __name__=="__main__":
    a,b=int(sys.argv[1]),int(sys.argv[2]); f=((a-1)*(2*b-1))//2
    for n in ([int(sys.argv[3])] if len(sys.argv)>3 else [f-1,f]):
        t=time.time(); R,cl=build(a,b,n); s=Solver('cadical153',bootstrap_with=cl); r=s.solve()
        print(a,b,'n',n,'formula',f,'SAT' if r else 'UNSAT',round(time.time()-t,1),flush=True)
        if r and n==f:
            m=set(x for x in s.get_model() if x>0); print('COUNTEREXAMPLE red',[e for e in R if R[e] in m])
