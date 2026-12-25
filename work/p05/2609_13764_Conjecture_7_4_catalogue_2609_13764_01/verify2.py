# literal four-point checks for Theorems 4 and 5, Corollary 6 and the four failing cores
import itertools as I
def bad(s):
    n=len(s)
    for i,j,k,l in I.combinations(range(n),4):
        b,a,d,c=s[i],s[j],s[k],s[l]
        if a<b<c<d and not any(a<s[t]<d for t in range(i+1,l) if t not in(j,k)): return True
    return False
def J(p,q): return [2*p[i//2]-1 if i%2==0 else 2*q[i//2] for i in range(2*len(p)-1)]
def sols(p): return [J(p,q) for q in I.permutations(range(1,len(p))) if not bad(J(p,q))]
def std(w): o=sorted(w); return [o.index(x)+1 for x in w]
# doubling (Theorem 5): inserting x' next to x, to the right just above (same word as left just below)
c=0
for n in range(1,8):
    for s in I.permutations(range(1,n+1)):
        if bad(s): continue
        for i in range(n):
            c+=1; assert not bad(std(list(s[:i+1])+[s[i]+.5]+list(s[i+1:])))
print('doubling ok',c)
# Theorem 4, with its explicit construction: w solution of p minus its maximum, s = w_1,(top two values),w_2...
c=0
for m in range(3,7):
    for p in I.permutations(range(1,m+1)):
        if p[1]!=m: continue
        r=[x for x in p if x!=m]
        for w in sols(r):
            s=[w[0],2*m-2,2*m-1]+w[1:]; assert not bad(s) and [(x+1)//2 for x in s[::2]]==list(p) and all(x%2 for x in s[::2]); c+=1
print('theorem 4 ok',c)
# four failing cores: fixed word, missing column gap g (after entry g), missing value gap h (between h and h+1)
def core(p,g,h):
    M=len(p);rows=[v+.5 for v in range(1,M) if v!=h];n=0
    def rec(w,i,left):
        nonlocal n
        w=w+[p[i]]
        if bad_end(w): return
        if i==M-1: n+=1; assert not bad(w); return
        if i+1==g: return rec(w,i+1,left)
        for r in left:
            x=w+[r]
            if not bad_end(x): rec(x,i+1,[q for q in left if q!=r])
    rec([],0,rows);return n
def bad_end(s): # occurrence whose last letter is the last entry
    l=len(s)-1;c=s[l]
    for i,j,k in I.combinations(range(l),3):
        if s[j]<s[i]<c<s[k] and not any(s[j]<s[t]<s[k] for t in range(i+1,l) if t not in(j,k)): return True
    return False
for p,g,h in (([2,1,5,4,8,3,7,6],2,4),([2,1,6,4,3,8,7,5],4,2),([3,2,6,1,5,4,8,7],6,4),([4,2,1,6,5,3,8,7],4,6)):
    print(p,'missing column gap',g,'value gap',h,'fillings:',core(p,g,h))
print('control, [2,1,4,3], gaps (1,1):',core([2,1,4,3],1,1), ' 21543 gaps (1,1):',core([2,1,5,4,3],1,1))
