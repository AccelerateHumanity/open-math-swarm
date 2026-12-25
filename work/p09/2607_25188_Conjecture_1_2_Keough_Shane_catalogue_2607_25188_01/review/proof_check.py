import subprocess,random,os,sys
import networkx as nx
d=os.path.dirname(os.path.abspath(__file__));exe='/root/lab/tmp/proof_check'
os.makedirs('/root/lab/tmp',exist_ok=True)
subprocess.run(['g++','-O2','-std=c++17','-o',exe,d+'/proof_check.cpp'],check=True)
G='/usr/bin/nauty-geng'
def run(name,args):
    p=subprocess.Popen([G,'-q']+args,stdout=subprocess.PIPE);print(name,flush=True)
    print(subprocess.run([exe],stdin=p.stdout,capture_output=True,text=True).stdout,flush=True)
for n in range(1,10): run(f'all graphs n={n}',[str(n)])
run('5-regular n=10',['-d5','-D5','10']); run('6-regular n=11',['-d6','-D6','11'])
random.seed(1);L=[]
for _ in range(1500): L.append(nx.random_regular_graph(6,13,seed=random.randrange(10**9)))
for _ in range(300): L.append(nx.random_regular_graph(8,15,seed=random.randrange(10**9)))
# near-extremal: K_{m,m+1} with a few edge switches/toggles
for _ in range(3000):
    m=random.choice([5,6]);g=nx.complete_bipartite_graph(m,m+1)
    for _ in range(random.randint(1,5)):
        a,b=random.sample(range(2*m+1),2)
        g.remove_edge(a,b) if g.has_edge(a,b) else g.add_edge(a,b)
    L.append(g)
inp=''.join(nx.to_graph6_bytes(g,header=False).decode() for g in L)
print('random n=11,13,15');print(subprocess.run([exe],input=inp,capture_output=True,text=True).stdout)
