import math
def L(q,k,mode):
    s=0.0; num=1.0; den=1.0; ffn=1.0
    for i in range(1,k-1):
        num*=(q-1); den*=(q-2-(i-1)); ffn*=(q-1-(i-1))
        if mode=='pow': s+=((q-1)/(q-2))**i
        elif mode=='mixed': s+=num/den
        else: s+=ffn/den
    return 1/(1+q/(q-1)*s)
def KM(q,k):
    best=None;bj=None;c=1.0
    for j in range(0,k-1):
        c*=(q-j)/q
        v=c*math.log((q-j)/(k-j-1))/math.log(q)
        if best is None or v<best: best,bj=v,j
    return best,bj
for mode in ['pow','mixed','ff']:
    fails=[]
    for k in range(3,101):
        qs=[q for q in range(2*k-3,k*k+1) if L(q,k,mode)>=KM(q,k)[0]]
        if qs: fails.append((k,qs[0],qs[-1],len(qs)))
    print(mode,fails)
q,k=17,10
for mode in ['pow','mixed','ff']: print(mode,L(q,k,mode),KM(q,k))
