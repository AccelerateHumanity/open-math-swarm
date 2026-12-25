"""Checks the explicit labeling of C_n (see writeup.md) directly against the definition."""
def labeling(n,k,m):
    D=k+1; r=D//2; R=D-r; c=(2*r+1)*R-r
    assert c==(D*D+1)//2
    s=(2*r+1)*n//c; Q=(2*r+1)*n-c*s; T=s*R-n
    if T<=0 or Q*R*m>T: return None
    h=lambda y:(y*Q)//T
    f=[]
    for x in range(n):
        g=lambda j:c*j-(2*r+1)*x+h(j*R-x)
        j=((2*r+1)*x)//c - (abs(x*Q)//T+3)//c - 3
        while g(j)<0: j+=1
        assert g(j-1)<0
        f.append([g(i) for i in range(j,j+m)])
    return f,c*m
def check(n,k,m,f,S):
    for x in range(n):
        assert len(set(f[x]))==m and min(f[x])>=0 and max(f[x])<=S
        for d in range(0,min(k,n//2)+1):
            y=(x+d)%n
            for a in f[x]:
                for b in f[y]:
                    if (x,a)!=(y,b): assert abs(a-b)>=k+1-d,(n,k,m,x,y,a,b)
if __name__=="__main__":
    tot=0
    for k in range(1,8):
        for m in range(1,5):
            D=k+1;r=D//2;R=D-r;c=(D*D+1)//2;n0=c*c*R*(m+1)
            hi=min(n0+2*c,3000); cnt=0; last=None
            for n in list(range(1,hi))+([n0,n0+1,n0+c//2] if n0>3000 and n0<60000 else []):
                res=labeling(n,k,m)
                if res is None: last=n; assert n<n0; continue
                check(n,k,m,*res); cnt+=1
            tot+=cnt
            print(k,m,"n0",n0,"verified",cnt,"largest n<",hi,"where construction does not apply",last,flush=True)
    print("total",tot)
