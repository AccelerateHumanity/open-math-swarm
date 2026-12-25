"""add first-order optimality (every vertex of an extremal limit has acute degree rho) to the N=5 SDP; usage base rho mode"""
import sys,pickle,subprocess
base,rho,mode=sys.argv[1],float(sys.argv[2]),int(sys.argv[3])
keys,C,flags,tl,d=pickle.load(open(base+'.pkl','rb'));n=len(keys);nb=len(tl)
one=(1,()); F=flags[one]; pr=[((0,1),(0,2)),((0,1),(1,2)),((0,2),(1,2))]
# pairs[3] order: (01,02),(01,12),(02,12): acute iff dot +,-,+  (01.12<0 at vertex 1)
ac={i for k,i in F.items() if k[0]>0 and k[1]<0 and k[2]>0}; assert ac
m=len(F); out=base+'_opt'
with open(out+'.dat-s','w') as f:
    f.write(f"{n}\n{nb+1}\n{' '.join(str(len(flags[t])) for t in tl)} -{n+1+2*m}\n{' '.join(map(str,d))}\n0 {nb+1} {n+1} {n+1} -1\n")
    for i,c in enumerate(C):
        e=[0.]*m
        for (t,a,b),v in c.items():
            f.write(f"{i+1} {tl.index(t)+1} {a+1} {b+1} {-v/(1 if a==b else 2)!r}\n")
            if t==one:
                for x,y in ((a,b),(b,a)): e[y]+=v/2*((x in ac)-rho)
        f.write(f"{i+1} {nb+1} {i+1} {i+1} -1\n{i+1} {nb+1} {n+1} {n+1} 1\n")
        for q in range(m):
            if e[q]: f.write(f"{i+1} {nb+1} {n+2+2*q} {n+2+2*q} {e[q]!r}\n{i+1} {nb+1} {n+3+2*q} {n+3+2*q} {-e[q]!r}\n")
s=subprocess.run(['csdp',out+'.dat-s',out+'.sol'],capture_output=True,text=True).stdout
print(rho,[l for l in s.splitlines() if 'objective' in l or 'Succ' in l or 'ail' in l])
