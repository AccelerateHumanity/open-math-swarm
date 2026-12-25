import re,sys
ok=0
for fn in sys.argv[1:]:
    for l in open(fn):
        if 'FOUND' in l and 'x' not in l.split()[0]:
            n=int(re.search(r'n=(\d+)',l)[1]);k=int(re.search(r'k=(\d+)',l)[1]);A=[int(x) for x in re.findall(r'\((\d+)\)',l)]
            assert len(set(A))==k; S={0}
            for a in A:
                T={(s+a)%n for s in S}; assert 0 not in T; S|=T
            ok+=1
print(ok,'witnesses verified')
