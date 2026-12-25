"""Certificates for the Lean proof.  A node (mx,rem,pre) stands for: pre is chosen, the other parts are <=mx with sum rem.
leaf code : base-16 digits of code assign the parts of pre (last chosen first) to places; the other parts go to the long leg R.
bin l r   : l = next part is mx, r = all other parts are < mx.
Labels 46: 0 centre, 1 leg12, 2 leg2, 3 leg1, 4 leg30.
Labels 61: 0 part at u, 1 part at w, 2 leg12, 3 leg2, 4 leaf(u), 5 leaf(w), 6 leaf(w), 7 middle, 8 leg30."""
import sys
sys.setrecursionlimit(100000)
def step46(st,x):
    new={}
    for (s,a,b,c),code in st.items():
        def add(k,l):
            new.setdefault(k,code*16+l)
        if s==0:add((x,a,b,c),0)
        if a+x<=12:add((s,a+x,b,c),1)
        if b+x<=2:add((s,a,b+x,c),2)
        if c+x<=1:add((s,a,b,c+x),3)
        add((s,a,b,c),4)
    return new
def good46(k):
    s,a,b,c=k
    return s>0 and s+a+b+c>=16
def step61(st,x):
    new={}
    for (s,t,a,b,c,d,e,m),code in st.items():
        def add(k,l): new.setdefault(k,code*16+l)
        if s==0:add((x,t,a,b,c,d,e,m),0)
        if t==0:add((s,x,a,b,c,d,e,m),1)
        if a+x<=12:add((s,t,a+x,b,c,d,e,m),2)
        if b+x<=2:add((s,t,a,b+x,c,d,e,m),3)
        if c+x<=1:add((s,t,a,b,c+x,d,e,m),4)
        if d+x<=1:add((s,t,a,b,c,d+x,e,m),5)
        if e+x<=1 and d:add((s,t,a,b,c,d,e+x,m),6)
        if m+x<=12:add((s,t,a,b,c,d,e,m+x),7)
        add((s,t,a,b,c,d,e,m),8)
    return new
def good61(k):
    s,t,a,b,c,d,e,m=k
    if s==0 or s+t+a+b+c+d+e+m<31:return False
    if t==0:return m==0
    return s+a+b+c>=16 and s+a+b+c+m<=28
def gen(n,step,good,st0):
    cnt=[0,0]
    def go(mx,rem,st):
        cnt[0]+=1
        for k,c in st.items():
            if good(k): cnt[1]+=1;return "(L %d)"%c
        if mx==0:
            assert rem>0
            return "(L 0)"
        if mx>rem: return go(mx-1,rem,st) if False else "(B (L 0) %s)"%go(mx-1,rem,st)
        return "(B %s %s)"%(go(mx,rem-mx,step(st,mx)),go(mx-1,rem,st))
    r=go(n,n,st0)
    return r,cnt
if __name__=="__main__":
    a,c=gen(46,step46,good46,{(0,)*4:0});print(c,len(a));open('/root/lab/tmp/c46.txt','w').write(a)
    a,c=gen(61,step61,good61,{(0,)*8:0});print(c,len(a));open('/root/lab/tmp/c61.txt','w').write(a)
