from verify import mobius
a=[5,6,3,3,2,4,5,1,2]; b=[3,5,2,4,1,3,6,2,5]; S=[(1,2),(3,4),(6,7)]
n,mu,M=mobius(a,b,S); assert (n,mu)==(443,-2)
sig=lambda z:[sum(v>=c for v in z[:k]) for k in range(1,9) for c in range(2,7)]
rows=sorted(M)
pk=lambda l: sum(d*32**i for i,d in enumerate(l))
K=30; tab=''; names=[]
for q in range(0,len(rows),K):
    nm='T%d'%(q//K+1); names.append(nm)
    tab+='/-- part of the table `T` -/\ndef %s : List (List ℕ × ℕ × ℤ) := [\n'%nm+',\n'.join('  (%s,\n    %s, %d)'%(list(z),pk(sig(z)),M[z]) for z in rows[q:q+K])+']\n\n'
tab+='/-- The interval `[a,b]`: compositions, their prefix counts, and the values `μ(a, ·)`. -/\ndef T : List (List ℕ × ℕ × ℤ) :=\n  '+' ++ '.join(names[:8])+' ++\n  '+' ++ '.join(names[8:])+'\n'
head=open('head.lean.txt').read(); 

stmt='∀ z ∈ %s, nb z.2.1 Tp = nb z.2.1 Tn + if z.1 = aL then 1 else 0'
pl=[pk(sig(z)) for z in rows for _ in range(max(0,M[z]))]; nl=[pk(sig(z)) for z in rows for _ in range(max(0,-M[z]))]
posneg='/-- packed counts of the elements with positive value -/\ndef Tp : List ℕ := [\n  '+',\n  '.join(map(str,pl))+']\n\n/-- packed counts of the elements with negative value, with multiplicity -/\ndef Tn : List ℕ := [\n  '+',\n  '.join(map(str,nl))+']\n\nlemma Tp_eq : Tp = T.flatMap fun x => List.replicate x.2.2.toNat x.2.1 := by decide +kernel\n\nlemma Tn_eq : Tn = T.flatMap fun x => List.replicate (-x.2.2).toNat x.2.1 := by decide +kernel\n'
sums=''.join('lemma T_sum%d : %s := by\n  decide +kernel\n\n'%(k+1,stmt%nm) for k,nm in enumerate(names))
sums+='lemma T_sum : %s := by\n  intro z hz\n  simp only [T, List.mem_append] at hz\n  rcases hz with '%(stmt%'T')
pat='h'
for _ in names[1:]: pat='('+pat+' | h)' if pat!='h' else '(h | h)'
sums+=pat[1:-1]+'\n'+''.join('  · exact T_sum%d z h\n'%(k+1) for k in range(len(names)))
open('solution.lean','w').write(head.replace('--TABLE--',tab).replace('--SUMS--',sums).replace('--POSNEG--',posneg).replace('--G40--',str(pk([16]*40))).replace('--IA--',str(rows.index(tuple(a)))).replace('--IB--',str(rows.index(tuple(b)))))
