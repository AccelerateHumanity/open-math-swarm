from exact import *
def closB(A,H):
    R=roots(H); 
    # group roots by plane via direct test: closure under strict cone, any product
    A=set(A);ch=sorted(A,key=sum);q=0
    Rl=sorted(R,key=sum)
    while q<len(ch):
        a=ch[q]
        for b in ch[:q]:
            cr=(a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
            k=max(range(3),key=lambda i:abs(cr[i]));i,j=[(1,2),(2,0),(0,1)][k];D=cr[k]
            # walk the dihedral system generated in the plane: brute force over roots
            for c in Rl:
                if c in A or cr[0]*c[0]+cr[1]*c[1]+cr[2]*c[2]: continue
                x=(c[i]*b[j]-c[j]*b[i])*D;y=(a[i]*c[j]-a[j]*c[i])*D
                if x>0 and y>0:A.add(c);ch.append(c)
        q+=1
    return A,len(R)
if __name__=="__main__":
    for be,L in [((3,3,8),[(0,1,0),(0,2,1),(1,1,3),(3,2,6),(5,6,15)]),((3,3,8),[(0,0,1),(1,1,3),(3,2,6),(5,6,15)]),((8,3,6),[(0,1,0),(0,2,1),(1,3,1),(3,1,2),(3,1,3)])]:
        print(be,"products",[[ip(a,b) for a in L] for b in L])
        for H in (15,30,60,120,240):
            A,n=closB([a for a in L if sum(a)<=H],H); print(H,"roots",n,"closure",len(A),"beta in:",be in A, sorted(A,key=sum)[:12],flush=True)
