import re
src=open('/home/user/open-math-swarm/work/p11/2511_08665_Question_4_3_6/solution.lean').read()
out=["Decoded from solution.lean: H_lambda has k = l(lambda) vertices 0..k-1; 'a' alone = loop at a, 'a-b' = edge.",
"Counts: number of homomorphisms G -> H_lambda of type mu, for mu running through the partitions of length k in the order listed."]
def det(M):
    from fractions import Fraction as F
    M=[[F(x) for x in r] for r in M];d=F(1)
    for c in range(len(M)):
        p=next((i for i in range(c,len(M)) if M[i][c]),None)
        if p is None:return 0
        if p!=c:M[c],M[p]=M[p],M[c];d=-d
        d*=M[c][c]
        for i in range(c+1,len(M)):
            f=M[i][c]/M[c][c];M[i]=[a-f*b for a,b in zip(M[i],M[c])]
    return d
for n in (8,9,10,11):
    Es=eval(re.search(r'def E%d : List \(List ℕ\) := (.*)'%n,src).group(1))
    out.append('\nn=%d  G: '%n+' '.join('%d-%d'%e for e in sorted((v-1-d,v) for v in range(n) for d in Es[v])))
    for k in range(1,n+1):
        rows=eval(re.search(r'def B%d_%d : List Row :=\n(.*?)\n\n'%(n,k),src,re.S).group(1).replace('⟨','(').replace('⟩',')'))
        out.append(' k=%d  det(counts) = %s'%(k,det([r[2] for r in rows])))
        for p,M,d,a in rows:
            E=[('%d'%x if x==y else '%d-%d'%(x,y)) for x in range(k) for y in range(x,k) if M>>(16*x+y)&1]
            out.append('  %s: %s | %s'%('.'.join(map(str,p)),' '.join(E) or '(no edges)',' '.join(map(str,d))))
open('/home/user/open-math-swarm/work/p11/2511_08665_Question_4_3_6/review/certificate_decoded.txt','w').write('\n'.join(out)+'\n')
