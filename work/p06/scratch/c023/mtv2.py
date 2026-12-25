import sys; sys.argv=['x']
exec(open('mtv.py').read().split('tests=[]')[0])
ps=list(primerange(11,60))
for k in range(1,7):
  for l in range(0,k+1):
    s=tuple([1]*l+[3]+[1]*(k-l)); sd=dual(s)
    ok=[TA(s,p)==TA(sd,p) for p in ps]; okn=[TA(s,p)==(-TA(sd,p))%p for p in ps]
    print('k',k,'l',l,s,'->',sd,'equal' if all(ok) else ('minus' if all(okn) else 'no'))
for k in range(1,4):
  for tail in ([1,1],[1],[1,1,1],[]):
    s=tuple([1,3]*k+tail); sd=dual(s)
    ok=all(TA(s,p)==TA(sd,p) for p in ps); print(s,sd,ok)
