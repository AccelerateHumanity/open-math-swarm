# Checks the infinite families: marked subtree S ('*(...)') -> pump(S) = '(.(..(.(' + S + '....))))', +12 vertices, +8 leaves.
import re,sys
from verify import build,cyc
sys.argv=['x','6','1']; exec(open('dp.py').read().split('T=[{}')[0])
def state(s):   # path-length state of a bracket string (None if a 6-cycle appears)
    st=[]; r=None
    for c in s:
        if c=='(': st.append(None); continue
        if c=='.': t=leaf
        else:
            p=st.pop(); t=(p[0],p[1],p[3])
        if not st: return t
        st[-1]=start(t) if st[-1] is None else ext(st[-1],t)
        assert st[-1]
trees={}
for line in open('dpm.log'):
    m=re.match(r'(\d+) L (\d+).* (\S*\*\S*)$',line)
    if m and 42<=int(m[1])<=53: trees[int(m[1])]=m[3]
assert len(trees)==12
for n,s in sorted(trees.items()):
    i=s.index('*'); d=0
    for j in range(i+1,len(s)):
        d+=(s[j]=='(')-(s[j]==')')
        if d==0: break
    A,S,B=s[:i],s[i+1:j+1],s[j+1:]
    pump=lambda t:'(.(..(.('+t+'....))))'
    assert state(S)==state(pump(S))==(26,48,32)
    out=[]
    for r in range(4):
        T_,G,l=build(A+S+B); N=len(G); e=G.number_of_edges()
        assert N==n+12*r and cyc(G,6)==0
        out.append((N,e,5*e>8*(N-1))); S=pump(S)
    print(s.replace('*',''),out)
