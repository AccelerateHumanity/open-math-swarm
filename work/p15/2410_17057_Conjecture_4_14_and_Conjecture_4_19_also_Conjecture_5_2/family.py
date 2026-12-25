"""Words in {d,u}: d = next smaller 'low' value (decreasing), u = next larger 'high' value (increasing).
F(w) = number of preimages of the permutation coded by w, by the recursion of the write-up; checked against brute force."""
import itertools, math, random, sys
def perm(w):
    lo=w.count('d'); a,b=lo,lo+1; r=[]
    for c in w:
        if c=='d': r.append(a); a-=1
        else: r.append(b); b+=1
    return tuple(r)
def contains(s):  # s top to bottom
    return any(s[i]<s[j]<s[j+1] for j in range(len(s)-1) for i in range(j))
def sc(t):
    st=[]; out=[]
    for x in t:
        while contains([x]+st): out.append(st.pop(0))
        st.insert(0,x)
    return tuple(out+st)
def table(w):
    m=len(w)
    F=[[0]*(m+1) for _ in range(m+1)]; G=[[0]*(m+1) for _ in range(m+1)]
    for i in range(m,-1,-1):
        F[i][i]=G[i][i]=1
        for j in range(i+1,m+1):
            F[i][j]=F[i][j-1] if w[j-1]=='d' or j==i+1 else G[i][j-1]
            if j==i+1: G[i][j]=1   # the first letter of an interval is always a left-to-right minimum
            elif w[j-1]=='d':
                # last block (k,j], ends in d; the part before is empty or is itself such a composition
                G[i][j]=sum(G[i][k]*F[k][j-1] for k in range(i,j))
    return F,G
def G(w): return table(w)[1][0][len(w)]
if __name__=="__main__":
    from collections import Counter
    assert sc((5,1,4,3,6,2))==(6,3,2,4,1,5)
    for n in range(1,9):
        C=Counter(sc(t) for t in itertools.permutations(range(1,n+1)))
        for w in map(''.join,itertools.product('du',repeat=n)):
            assert C[perm(w)]==table(w)[0][0][n],w
    print("recursion = brute force for all words up to length 8")
    for m in range(3,17):
        b=max((G(''.join(w)+'d'),''.join(w)+'d') for w in itertools.product('du',repeat=m-1))
        print("n",m+1,b[0],b[1],"2^(n-2)=",2**(m-1),"rate",round(b[0]**(1/m),4),flush=True)
    random.seed(1)
    for m in (24,40,60,90):
        best=('',0)
        for s in range(4):
            w=[random.choice('dddu') for _ in range(m-1)]+['d']; v=G(w); stale=0
            while stale<(400 if m<60 else 250):
                x=w[:]
                if random.random()<.5: i=random.randrange(m-1); x[i]='u' if x[i]=='d' else 'd'
                else: i,j=random.randrange(m-1),random.randrange(m-1); x.insert(j,x.pop(i)); x[-1]='d'
                y=G(x)
                if y>v: w,v,stale=x,y,0
                else: stale+=1
            if v>best[1]: best=(''.join(w),v)
        print(m+1,best[1],best[0],"rate",math.exp(math.log(best[1])/m),flush=True)
