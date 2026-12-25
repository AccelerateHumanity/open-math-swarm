from verify import mobius
a=[5,6,3,3,2,4,5,1,2]; b=[3,5,2,4,1,3,6,2,5]; S=[(1,2),(3,4),(6,7)]
n,mu,M=mobius(a,b,S); assert (n,mu)==(443,-2)
sig=lambda z:[sum(v>=c for v in z[:k]) for k in range(1,9) for c in range(2,7)]
rows=sorted(M)
tab=',\n'.join('  (%s, %s, %d)'%(list(z),sig(z),M[z]) for z in rows)
head=open('head.lean.txt').read(); 
open('solution.lean','w').write(head.replace('--TABLE--',tab).replace('--IA--',str(rows.index(tuple(a)))).replace('--IB--',str(rows.index(tuple(b)))))
