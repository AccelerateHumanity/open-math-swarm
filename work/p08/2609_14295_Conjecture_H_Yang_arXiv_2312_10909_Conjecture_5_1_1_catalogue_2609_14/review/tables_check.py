import re,subprocess
t=open('solution.lean').read()
def lt(n): return eval(re.search(r'def '+n+r' .*?:=\s*(\[\[.*?\]\])',t,re.S).group(1))
x=subprocess.run(['pdftotext','-layout','-f','17','-l','18','/root/lab/papers/2312.10909v1.pdf','-'],capture_output=True,text=True).stdout
r=[list(map(int,l.split())) for l in x.splitlines() if re.fullmatch(r'\s*[1-5](\s+\d+){11}\s*',l)]
print(lt('table1')==[a[1:] for a in r[:5]], lt('table2')==[a[1:] for a in r[5:10]], [a[0] for a in r[:10]])
for name in('p','pb'):
    fb=[];ff=[];n=0
    for l in open('thresholds_results.txt'):
        m=re.match(r'(p|pb) k (\d) m (\d+) printed (\d+) last_failure (\d+)',l)
        if m and m[1]==name:
            n+=1;k,mm,T,L=map(int,m.groups()[1:])
            if L>=T: ff.append((k,mm))
            if L+k>=T: fb.append((k,mm))
            else: print('backward ok',name,k,mm,T,L+k)
    print(name,n,'forward false',ff,'backward false',len(fb))
