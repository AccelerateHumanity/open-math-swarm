import sys
sys.argv = [sys.argv[0], '200']
exec(open('/home/user/open-math-swarm/work/s07/2611_11972_Conjecture_1_2/numerics.py').read().split("cases =")[0])
def z2(m, n):  # paper convention zeta(m,n) = sum_{k<l} 1/(k^m l^n)
    return pari('zetamult([%d,%d])' % (n, m))
for b in [0, 2, 4, 6, 8]:
    w = b + 4
    x = sharp([(1, 1)]*b + [(2, -1)]*2)
    names = ['z(%d)' % w]; vals = [pari('zeta(%d)' % w)]
    for i in range(3, w-2, 2):
        if i <= w-i: names.append('z(%d)z(%d)' % (i, w-i)); vals.append(pari('zeta(%d)*zeta(%d)' % (i, w-i)))
    Se = sum(z2(w-n, n) for n in range(2, w, 2)); So = sum(z2(w-n, n) for n in range(3, w, 2))
    names += ['Se']; vals += [Se]
    v = pari.vector(len(vals)+1, [x]+vals); rel = pari.lindep(v)
    resid = sum(rel[i]*v[i] for i in range(len(v)))
    print(b, w, list(zip(['T']+names, [int(t) for t in rel])), pari('precision(%s,5)' % resid))
