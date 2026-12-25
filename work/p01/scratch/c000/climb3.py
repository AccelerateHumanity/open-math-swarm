import math,subprocess,sys,random
seed=int(sys.argv[1]);random.seed(seed)
P=lambda k,z,r=1,o=0:[(r*math.cos(2*math.pi*i/k+o),r*math.sin(2*math.pi*i/k+o),z) for i in range(k)]
S={'prism5':P(5,0)+P(5,1),'anti5':P(5,0)+P(5,1,1,math.pi/5),'frust5':P(5,0)+P(5,1,.6),'bipyr5':P(5,0)+[(0,0,1),(0,0,-1)],'anti4':P(4,0)+P(4,1,1,math.pi/4),'prism3+':P(3,0)+P(3,1)+P(3,.5,1,math.pi),'cap5':P(5,0)+[(.3,0,1),(-.3,0,1)],'sixplus':P(3,0)+P(3,1,1,math.pi/3)+[(0,0,1.4)],
 'anti5cap':P(5,0)+P(5,1,1,math.pi/5)+[(0,0,-.5)],'icosa':P(5,.45,.89)+P(5,-.45,.89,math.pi/5)+[(0,0,1),(0,0,-1)],'dimin':P(5,.45,.89)+P(5,-.45,.89,math.pi/5)+[(0,0,1)],'anti7':P(7,0)}
S['tridim']=[p for p in S['icosa'][:-1]][1:]
del S['anti7']
L=list(S.items());random.shuffle(L)
for k,V in L:
    V=[tuple(z+random.gauss(0,.02) for z in p) for p in V]
    r=subprocess.run(['/root/lab/tmp/k3',str(len(V)),str(seed),'130'],input=' '.join(str(z) for p in V for z in p),text=True,capture_output=True).stdout
    print(k,r,flush=True)
