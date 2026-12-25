"""independent exact check: argv file with PATH lines; prints closure data; writes indecomposables of closure of labels"""
import sys
n=8; E=[(0,2),(2,3),(1,3),(3,4),(4,5),(5,6),(6,7)]
G=[[2*(i==j) for j in range(n)] for i in range(n)]
for i,j in E: G[i][j]=G[j][i]=-1
ip=lambda x,y:sum(x[i]*G[i][j]*y[j] for i in range(n) for j in range(n))
add=lambda x,y:tuple(a+b for a,b in zip(x,y))
def refl(a,x):
    c=ip(a,x); return tuple(p-c*q for p,q in zip(x,a))
I=[tuple(int(i==j) for j in range(n)) for i in range(n)]
th=(2,3,4,6,5,4,3,2)
def closure(A):
    A=set(A)
    while 1:
        N={add(x,y) for x in A for y in A if ip(x,y)==-1}-A
        if not N:return A
        A|=N
def check(p):
    w=I[:] # images of simple roots
    app=lambda w,x:tuple(sum(x[j]*w[j][i] for j in range(n)) for i in range(n))
    for a in p:
        assert ip(a,a)==2 and min(a)>=0
        if min(app(w,a))<0:return False
        w=[app(w,refl(a,e)) for e in I]  # w s_a
    return w==[refl(th,e) for e in I]
if __name__=="__main__":
    out=open(sys.argv[2],"w")
    for l in open(sys.argv[1]):
        p=[tuple(map(int,x)) for x in l.split()[1:]]
        C=closure(p); ind=sorted(x for x in C if not any(ip(x,y)==1 and tuple(a-b for a,b in zip(x,y)) in C for y in C))
        print("path ok",check(p),"labels",len(set(p)),"closure",len(C),"theta in",th in C,"indec",len(ind), "labels not indec",len(set(p)-set(ind)))
        out.write(" ".join("".join(map(str,x)) for x in ind)+"\n")
