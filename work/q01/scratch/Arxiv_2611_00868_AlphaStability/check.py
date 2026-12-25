# all balanced f, n<=4: min over f of E[(T f)^a]-dictator
import numpy as np, itertools
worst=9
for n in (1,2,3,4):
    N=2**n; H=np.array([[bin(i^j).count('1') for j in range(N)] for i in range(N)])
    F=np.zeros((0,N)); C=list(itertools.combinations(range(N),N//2)); F=np.zeros((len(C),N))
    for k,c in enumerate(C): F[k,list(c)]=1
    for r in np.linspace(0,1,41):
        K=((1+r)/2)**(n-H)*((1-r)/2)**H; Z=np.clip(F@K,0,None)
        for a in (.5,.55,.6,.7,.8,.9,.97):
            d=(((1+r)/2)**a+((1-r)/2)**a)/2
            worst=min(worst,((Z**a).mean(1)-d).min())
print("functions n=4:",len(C),"min gap",worst)
