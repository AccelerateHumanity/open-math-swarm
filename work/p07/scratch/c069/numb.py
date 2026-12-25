import sys
sys.path.insert(0,'.')
def mulsp(a,s): # *(1+x^s)
    r=a+[0]*s
    for i,c in enumerate(a): r[i+s]+=c
    return r
N=[[1]] # num(0)=1
M=int(sys.argv[1])
def lc(a): return [i for i in range(1,len(a)-1) if a[i]*a[i]<a[i-1]*a[i+1]]
def uni(a):
    h=len(a)//2; return all(a[i]<=a[i+1] for i in range((len(a)-1)//2)) and a==a[::-1]
for m in range(1,M+1):
    A=N[m-1]; j=0
    while m%(1<<j)==0: A=mulsp(A,1<<(j+1)); j+=1
    P=N[m//2]; B=[0]*(2*len(P)-1); B[::2]=P
    for _ in range(2*m): B=mulsp(B,1)
    assert len(A)==len(B),(len(A),len(B),m)
    N.append([a+b for a,b in zip(A,B)])
    c=N[m]; L=lc(c)
    if m==2: print(c)
    if L or not uni(c): print("num_B n=",2*m,"LCviol",L[:5],"sym-unimodal",uni(c),flush=True)
print("checked n<=",2*M+1)
