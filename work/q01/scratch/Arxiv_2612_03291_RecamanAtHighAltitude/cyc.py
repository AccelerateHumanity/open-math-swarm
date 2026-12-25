# checks one explicit word: 4 witnessed rises whose run-graph is a 4-cycle; V-rank; grid construction
from rank import data,analyse
def word(p):
    h=0;w=''
    for x in p[:-1]: w+='+'*(x-h)+'-';h=x-1
    return w+'+'*(p[-1]-h)
w=word([1,0,-1,-1,2,1,1,4,3,3,3,4]);u,d,run,res=data(w)
print(w,len(w),'W',len(res),'D',len(d))
print('edges (run s,run t,r):',[(run[s],run[t],r) for t,(r,S) in res.items() for s in S])
print(analyse(w))
