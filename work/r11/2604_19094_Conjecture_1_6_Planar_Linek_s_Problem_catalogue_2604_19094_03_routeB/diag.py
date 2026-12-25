import sys; sys.argv=['x','clos_keys.pkl','8','2520','2']
exec(open('cover2.py').read().split('if __name__')[0])
g=good
for it in range(3):
    c={}; ng={s:step(s,g,c)&g[s] for s in g}
    print('iter',it)
    for s in sorted(ng,key=lambda s:(s[0][1],s)):
        if s[0][1]>5: continue
        m=np.nonzero(g[s]&~ng[s])[0]
        if len(m): print(s,'k',k[s[0]],len(m),[int(x) if x<LM/2 else int(x)-LM for x in m[:14]])
    g=ng
