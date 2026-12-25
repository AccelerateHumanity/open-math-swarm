import re
src=open('flag5.py').read()
# replace type list by realizable ones
pre="""
def fromcode(code):
    T=trip(5); s=[]
    for t in range(10):
        d=(code>>(2*(9-t)))&3; s.append(0 if d==0 else T[t][d-1]+1)
    return tuple(s)
R5=set()
for line in open('/root/lab/tmp/A/e5.txt'):
    s=fromcode(int(line.split()[0]))
    for p in itertools.permutations(range(5)): R5.add(relabel(s,5,p))
print('realizable labelled',len(R5))
"""
src=src.replace('if __name__=="__main__":',pre+'if __name__=="__main__":').replace("lab=extend5()","lab=sorted(R5); assert R5<=set(extend5())")
exec(src)
