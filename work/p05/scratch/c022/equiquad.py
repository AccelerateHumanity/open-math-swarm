# brute force check of the permutation form: sigma, sigma*alpha of type 4^N, transitive -> cycles of sigma^2*alpha
import sys
def run(N):
    n=4*N; s=[(i&~3)|((i+1)&3) for i in range(n)]; al=[-1]*n; mn=[99,0]
    def cyc(p):
        seen=set();c=[]
        for i in range(n):
            if i not in seen:
                l=0
                while i not in seen: seen.add(i);i=p[i];l+=1
                c.append(l)
        return c
    def ok(i):  # partial face walks h->al[s[h]] : closed ones must have length 4, open <=4
        h=i;l=0
        while True:
            t=al[s[h]]
            if t<0: break
            h=t;l+=1
            if h==i: return l==4
            if l>4: return False
        return l<=3
    def rec():
        try:i=al.index(-1)
        except ValueError:
            st=[0];S={0}
            while st:
                h=st.pop()
                for t in(s[h],al[h]):
                    if t not in S:S.add(t);st.append(t)
            if len(S)==n:
                f=[al[s[h]] for h in range(n)]
                if set(cyc(f))=={4}: mn[1]+=1; mn[0]=min(mn[0],len(cyc([al[s[s[h]]] for h in range(n)])))
            return
        for j in range(i+1,n):
            if al[j]<0:
                al[i]=j;al[j]=i
                if all(ok(k) for k in range(n)): rec()
                al[i]=al[j]=-1
    rec(); return mn
for N in range(1,int(sys.argv[1])+1): print(N,"min cycles, labelled count",run(N),flush=True)
