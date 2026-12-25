from collections import Counter
R=[tuple(map(int,l.split())) for l in open('/root/lab/tmp/th2.txt') if l[0].isdigit()]
names='AvwurT'
c=Counter()
for x in R:
  for i in range(6):
    for j in range(6):
      if i!=j:
        for m in range(1,7):
          for D in (1,2,3):
            e=D*x[i]-m*x[j]
            if abs(e)<=6: c[(f"{D}{names[i]}={m}{names[j]}+{e}")]+=1
print(c.most_common(25))
