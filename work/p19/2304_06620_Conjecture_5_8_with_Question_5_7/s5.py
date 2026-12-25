import ast, itertools
cand={'s+u':lambda s,u,e:(s+u)%e,'s-u':lambda s,u,e:(s-u)%e,'u-s':lambda s,u,e:(u-s)%e,'-s-u':lambda s,u,e:(-s-u)%e,'s+2u':lambda s,u,e:(s+2*u)%e,'s-2u':lambda s,u,e:(s-2*u)%e}
for dom in ('S','T','U'):
  for k,f in cand.items():
    fails=0;tot=0
    for l in open('s1.txt'):
        e=int(l.split()[0]); S=set(ast.literal_eval(l[l.index('['):l.index(']')+1]))
        T={x for x in S if -x%e in S};U=S-T
        D={'S':S,'T':T,'U':U}[dom]
        for u in U:
            for s in D:
                tot+=1
                if f(s,u,e) not in S: fails+=1
    print(dom,k,"fails",fails,"/",tot)
