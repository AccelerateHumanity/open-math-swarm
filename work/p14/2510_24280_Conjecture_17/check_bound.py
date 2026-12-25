# Checks |oi_X(h)-oi_Y(h)| <= min(S)-1 and o1_X(h)+o2_Y(h) >= h-(min(S)-1), o1_X+o2_X <= h.
import random
random.seed(1); worst=0; n=0
for t in range(1500):
    M=random.randint(1,40); S=sorted(random.sample(range(1,M+1),random.randint(1,min(M,7)))); m=S[0]
    H=400; o={X:[] for X in ('FF','FA','AF','AA')}
    for h in range(H):
        for X in o:
            c=[(s+o[X[::-1]][h-s][1],o[X[::-1]][h-s][0]) for s in S if s<=h]
            if not c: r=(0,0)
            else:
                b=max(a for a,_ in c); T=[y for a,y in c if a==b]
                r=(b,max(T) if X[0]=='F' else min(T))
            o[X].append(r)
        for X in o:
            assert sum(o[X][h])<=h
            for Y in o:
                assert o[X][h][0]+o[Y][h][1]>=h-(m-1)
                for i in (0,1):
                    d=abs(o[X][h][i]-o[Y][h][i]); assert d<=m-1
                    if m>1 and d/(m-1)>worst: worst=d/(m-1); w=(S,h,X,Y,d)
    n+=1
print(n,'sets, all assertions hold; largest ratio to min S - 1:',worst,w)
