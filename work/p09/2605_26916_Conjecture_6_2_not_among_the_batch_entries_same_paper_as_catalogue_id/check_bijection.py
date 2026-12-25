# Own check of the published lattice bijection z -> z* (transfer b_C = a_C - max a_{>C}, deficits d fixed),
# for all preorders on n<=4 points and all z in a box: gauge preserved, inverse = same map for the opposite preorder.
import itertools
def preorders(n):
    ps=[(i,j) for i in range(n) for j in range(n) if i!=j]
    for bits in range(1<<len(ps)):
        r=[[i==j for j in range(n)] for i in range(n)]
        for k,(i,j) in enumerate(ps):
            if bits>>k&1: r[i][j]=True
        if all(not(r[i][j] and r[j][k]) or r[i][k] for i in range(n) for j in range(n) for k in range(n)): yield r
def maj(r,z):
    n=len(z); return [max([0]+[z[f] for f in range(n) if r[e][f]]) for e in range(n)]
def gauge(r,z): a=maj(r,z); return max(a)+sum(a)-sum(z)
def phi(r,z):
    n=len(z); a=maj(r,z)
    b=[a[e]-max([0]+[a[f] for f in range(n) if r[e][f] and not r[f][e]]) for e in range(n)]
    memo={}
    def h(e):  # height for the opposite order
        if e not in memo: memo[e]=b[e]+max([0]+[h(f) for f in range(n) if r[f][e] and not r[e][f]])
        return memo[e]
    return tuple(h(e)-a[e]+z[e] for e in range(n))
tot=bad=0
for n in range(1,5):
    for r in preorders(n):
        s=[list(c) for c in zip(*r)]
        for z in itertools.product(range(-2,4) if n<4 else range(-1,3),repeat=n):
            w=phi(r,z); tot+=1
            bad+= gauge(r,z)!=gauge(s,w) or phi(s,w)!=z
print("cases",tot,"failures",bad)
