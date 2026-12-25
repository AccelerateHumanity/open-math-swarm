# The table inside review_proof.json must equal the Lean table.
import json,re,ast,os
d=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..')
t=json.load(open(d+'/review_proof.json'))['proof_in_words'].split('TABLE (v: S | R | T)\n')[1].split('\nEND')[0]
P=lambda s:[tuple(map(int,m)) for m in re.findall(r'\((-?\d+),(-?\d+)\)',s)]
A=[(P(l.split(': ')[0])[0],*map(P,l.split(': ')[1].split('|'))) for l in t.split('\n')]
s=open(d+'/solution.lean').read(); s=s[s.index('def cert :'):]; s=s[s.index(':= [')+3:]
print(len(A),A==ast.literal_eval(s[:s.index('/--')].strip()))
v,S,R,T=A[2]; E=[(0,0),(1,0),(-1,0),(0,1),(0,-1),(1,-1),(-1,1)]
print('row 3 max det',max(abs(2*(x[1]-y[1]-e[1])+(x[0]-y[0]-e[0])) for X in (S+R,S+T) for x in X for y in X if x!=y for e in E))
s14=open(d+'/small.json').read(); j=json.loads(s14); from math import gcd
print({n:sum(gcd(c[0],int(n))>1 for c in j[n]) for n in('14','15')})
