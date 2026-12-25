import subprocess,sys,os
# run groups from hard.txt with index i % M == j ; skip ones already in out file
j,M=int(sys.argv[1]),int(sys.argv[2]); out=f'out{j}.txt'
done=set(l.split()[0]+' '+l.split()[1] for l in open(out)) if os.path.exists(out) else set()
L=[l.split(None,2) for l in open('hard.txt')]
L=sorted(L,key=lambda t:-int(t[0]))
for i,(n,k,g) in enumerate(L):
    if i%M!=j: continue
    g=eval(g)
    key="G="+"x".join(map(str,g))+" n="+n
    if key in done: continue
    o=subprocess.run(['./zs',k]+[str(x) for x in g],capture_output=True,text=True).stdout.strip()
    if o.split()[0]+' '+o.split()[1] in done: continue
    open(out,'a').write(o+'\n')
