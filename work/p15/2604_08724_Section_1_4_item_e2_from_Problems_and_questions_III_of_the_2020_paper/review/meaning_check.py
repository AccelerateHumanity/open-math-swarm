"""Compare, for all subsets A of small groups, the Lean definition of a right subfactor (inclusion-maximal
B with AB direct, by brute force over all B) with the paper's criterion (1): A^-1 A n B B^-1 = {1}, A^-1 A B = G."""
import itertools
def cyc(n): return n,[[(i+j)%n for j in range(n)] for i in range(n)]
def s3():
    P=list(itertools.permutations(range(3)));ix={p:i for i,p in enumerate(P)}
    return 6,[[ix[tuple(p[q[k]] for k in range(3))] for q in P] for p in P]
def run(name,G):
    n,m=G; e=next(i for i in range(n) if all(m[i][j]==j for j in range(n)))
    inv=[next(j for j in range(n) if m[i][j]==e) for i in range(n)]
    S=[[i for i in range(n) if k>>i&1] for k in range(1<<n)]
    bad=0;pairs=set()
    for A in range(1<<n):
        D=[len({m[a][b] for a in S[A] for b in S[B]})==len(S[A])*len(S[B]) for B in range(1<<n)]
        M={B for B in range(1<<n) if D[B] and not any(D[B|1<<i] for i in range(n) if not B>>i&1)}
        q={m[inv[a]][b] for a in S[A] for b in S[A]}
        M1={B for B in range(1<<n) if q&{m[b][inv[c]] for b in S[B] for c in S[B]}=={e}
            and len({m[x][b] for x in q for b in S[B]})==n}
        if A==0: assert M=={(1<<n)-1}
        elif M!=M1: bad+=1
        z=[len(S[B]) for B in M]; pairs.add((min(z),max(z)))
        if name=='Z6' and A==3: print('Z6, A={0,1}: lower,upper =',min(z),max(z))
    print(name,'nonempty A where definitions differ:',bad,' (lower,upper) pairs:',sorted(pairs))
for n in range(2,9): run('Z%d'%n,cyc(n))
run('S3',s3())
