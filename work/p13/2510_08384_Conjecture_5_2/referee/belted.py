"""Referee's independent check: belted sums from random Morse words (cups, caps, crossings).
A word starts and ends with 2 strands. Link = belt around the 2 strands + closure of the word."""
import random, sys, warnings
warnings.filterwarnings('ignore')
import snappy
from spherogram import Crossing, Strand, Link
BELT=[('cup',0),('x',1,1),('x',2,1),('x',2,1),('x',1,1),('cap',0)]
# x(i,s): strands i,i+1 cross; s=1: the strand going from position i to i+1 is over
def build(word):
    objs=[]; bot=[Strand(),Strand()]; objs+=bot; top=[(b,1) for b in bot]
    for e in word:
        i=e[1]
        if e[0]=='x':
            c=Crossing(); objs.append(c)
            # counterclockwise corners: SW,SE,NE,NW ; under strand must be slots 0,2
            sw,se,ne,nw=(1,2,3,0) if e[2]==1 else (0,1,2,3)
            c[sw]=top[i]; c[se]=top[i+1]; top[i],top[i+1]=(c,nw),(c,ne)
        elif e[0]=='cup':
            s=Strand(); objs.append(s); top[i:i]=[(s,0),(s,1)]
        else:
            a,b=top[i],top[i+1]; s=Strand(); objs.append(s); s[0]=a; s[1]=b; del top[i:i+2]
    assert len(top)==2
    for b,t in zip(bot,top): b[0]=t
    return Link(objs)
def through(w):
    # follow the strings combinatorially: bottom 0 must join top 0 and bottom 1 top 1, no closed loops
    import networkx as nx
    G=nx.Graph(); top=['b0','b1']; G.add_nodes_from(top); k=0
    for e in w:
        i=e[1]
        if e[0]=='x': top[i],top[i+1]=top[i+1],top[i]
        elif e[0]=='cup':
            a,b=('c',k),('d',k); k+=1; G.add_edge(a,b); top[i:i]=[a,b]
        else: G.add_edge(top[i],top[i+1]); del top[i:i+2]
    cc=list(nx.connected_components(G))
    return len(cc)==2 and nx.has_path(G,'b0',top[0]) and nx.has_path(G,'b1',top[1]) and not nx.has_path(G,'b0','b1')
def rnd(rng):
    # finger moves / clasps: up to 6 strands
    while True:
        n=2; w=[]
        for _ in range(rng.randint(9,16)):
            r=rng.random()
            if r<.16 and n<6: w.append(('cup',rng.randint(0,n))); n+=2
            elif r<.28 and n>2: w.append(('cap',rng.randint(0,n-2))); n-=2
            else: w.append(('x',rng.randint(0,n-2),rng.choice([1,-1])))
        while n>2: w.append(('cap',rng.randint(0,n-2))); n-=2
        try: L=build(BELT+w)
        except Exception: continue
        if len(L.link_components)!=3: continue
        # both other components must run once through the belt (exactly one meets each string slot):
        # exclude closed extra components and strings that turn back or swap
        if through(w): return w
def vol(ws):
    L=build(BELT+[e for w in ws for e in w]); assert len(L.link_components)==3
    L.simplify('global'); M=L.exterior()
    if M.num_cusps()!=3: return None
    for _ in range(15):
        if M.solution_type()=='all tetrahedra positively oriented': return float(M.volume())
        M.randomize()
    return None
if __name__=='__main__':
    rng=random.Random(20251); pool=[]; seen=set(); tries=0
    # sanity: a clasp pair with belt = Borromean type
    while len(pool)<16 and tries<4000:
        tries+=1; w=rnd(rng)
        try: v=vol([w])
        except Exception as ex: continue
        if v and v>1 and round(v,5) not in seen: seen.add(round(v,5)); pool.append((w,v)); print(len(pool)-1,v,flush=True)
    bad=ok=non=0
    for i in range(len(pool)):
        for j in range(i,len(pool)):
            w2=pool[j][0]
            v=vol([pool[i][0],w2])
            if v is None: non+=1; print('nosol',i,j); continue
            if abs(v-pool[i][1]-pool[j][1])>1e-6: bad+=1; print('BAD',i,j,v,pool[i][1]+pool[j][1])
            else: ok+=1
    print('tries',tries,'ok',ok,'bad',bad,'no solution',non)
