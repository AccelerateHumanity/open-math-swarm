# simulate the staged strategy with small k; check every per-round invariant exactly against random/greedy Alice
import random,itertools
from fractions import Fraction as Q
def run(n,k,r,g,mode,seed,stages):
    random.seed(seed); E=list(itertools.combinations(range(n),2)); col={}
    sets=[frozenset(s) for s in itertools.combinations(range(n),k)]
    ed={s:list(itertools.combinations(sorted(s),2)) for s in sets}
    V=set()
    def table():
        P=Q(0);ph={}
        for s in sets:
            if s&V: continue
            u=[]
            for e in ed[s]:
                c=col.get(e)
                if c=='b':break
                if c is None:u.append(e)
            else:
                w=1/r**len(u);P+=w
                for e in u:ph[e]=ph.get(e,0)+w
        return P,ph
    P0=table()[0]
    def alice(ph,star):
        fr=[e for e in E if e not in col]
        if not fr:return None
        if mode=='rand':return random.choice(fr)
        if mode=='star':
            s=[e for e in fr if e in star]
            if s:return random.choice(s)
        return max(fr,key=lambda e:(ph.get(e,0),random.random()))
    col[alice(table()[1],[])]='r'
    P,_=table(); P1=r*P0; assert P<=P1
    C=list(range(n)); eta=3-r; rounds=0
    for i in range(stages):
        if not C:break
        M=len(C); v=random.choice(C); V.add(v); Pi=P1*(1+g)**i; tau=g*Pi/M
        key=lambda x:(min(v,x),max(v,x))
        star={key(x) for x in C if x!=v}; D=max(sum(col.get((min(x,y),max(x,y)))=='r' for y in C if y!=x) for x in C)
        I=B=0; P,ph=table(); assert P<=Pi; Om=P; T=0; new=0
        while sum(e not in col for e in star)>=2:
            for j in range(2):
                fr=[e for e in E if e not in col]
                f=max(fr,key=lambda e:ph.get(e,0)+(tau if e in star else 0))
                col[f]='b'; B+=f in star; P,ph=table()
            e=alice(ph,star); 
            if e is not None: col[e]='r'; I+=e in star; new+=1
            P,ph=table(); O2=P+tau*((r-1)*I-B); assert O2<=Om-eta*tau; Om=O2; T+=1; rounds+=1
        assert T<=(1+1/g)*M/eta and P<=Pi*(1+g)
        bl=[x for x in C if x!=v and col.get(key(x))=='b']
        assert len(bl)>=((r-1)*(M-2-D)-Q(M)/g)/r
        C=bl
    return rounds
tot=0
for seed in range(12):
    for mode in('rand','star','greedy'):
        for k in(3,4): tot+=run(10,k,random.choice([Q(5,2),Q(14,5)]),Q(random.choice([1,3,20])),mode,seed,3)
print('invariants ok, rounds',tot)
