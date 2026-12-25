# Compares the tables printed in writeup.md / small.json with those in solution.lean.
import re,ast,json,os
d=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..')
src=open(d+'/solution.lean').read()
s=src[src.index('def cert :'):]; s=s[s.index(':= [')+3:]; cert=ast.literal_eval(s[:s.index('/--')].strip())
pts=lambda t:[tuple(map(int,m)) for m in re.findall(r'\((-?\d+),\s*(-?\d+)\)',t)]
rows=[[pts(c) for c in l.split('|')[1:5]] for l in open(d+'/writeup.md') if re.match(r'\| \(',l)]
print('writeup table equals Lean table:',[(r[0][0],*r[1:]) for r in rows]==[tuple(r) for r in cert])
for v,S,R,T in cert: print(v,S,R,T,sep=' | ')
j=json.load(open(d+'/small.json')); print(type(j).__name__,str(j)[:300])
