# random test of the inequality T>=0 (section 4 of the write-up)
import random
def run(k):
    mn=9
    for _ in range(k):
        n1=random.randint(1,6);n2=random.randint(0,6);D=random.randint(1,4);lam=random.random()
        rnd=lambda:random.choice([0,1,random.random()])
        x=[lam*rnd() for _ in range(n1)];y=[lam+(1-lam)*rnd() for _ in range(n2)]
        z=[a*rnd() for a in x];w=[a*rnd() for a in y]
        c=sum(x)-sum(z);W=sum(w)
        if c>W and c>0: z=[a-(a-b)*W/c for a,b in zip(x,z)]
        elif W>0: w=[a*c/W for a in w]
        n=n1+n2;deg=[0]*n;E=[];pr=[(i,j) for i in range(n) for j in range(i)];random.shuffle(pr)
        mode=random.random()
        for i,j in pr:
            if mode<.4 and (i<n1)==(j<n1):continue
            if deg[i]<D and deg[j]<D:E.append((j,i));deg[i]+=1;deg[j]+=1
        s=0
        for u,v in E:
            if v<n1:q=(1-z[u])*(1-z[v])
            elif u<n1:q=(1-x[u])*(1-w[v-n1])
            else:q=(1-y[u-n1])*(1-y[v-n1])
            s+=1-q
        mn=min(mn,(1-lam)*D*(sum(x)+sum(y))+lam*lam*len(E)-s)
    return mn
print("min slack",run(600000))
