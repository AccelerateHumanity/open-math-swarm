import json,subprocess,numpy as np
L=json.load(open("/root/lab/tmp/lm10.json"));I=sorted({i for a in L for i in a[:2]});open("/root/lab/tmp/idx","w").write("\n".join(map(str,[i+1 for i in I])))
g=subprocess.run("nauty-geng -c -q 10 | awk 'NR==FNR{a[$1]=1;next} FNR in a' /root/lab/tmp/idx - > /root/lab/tmp/g10.g6; /root/lab/tmp/lm < /root/lab/tmp/g10.g6",shell=True,capture_output=True).stdout
P=np.frombuffer(g,dtype=np.int64).reshape(-1,10);D={i:np.exp(2j*np.pi*np.roots([1.]+[float(x) for x in P[j][::-1]]).real) for j,i in enumerate(I)}
r=[(max(abs((D[a]**q).sum()-(D[b]**q).sum()) for q in (1,2,3)),a,b,s,t) for a,b,s,t,_,_ in L];r.sort();print(len(r),r[:5])
