import sys
a=open('A.lean').read(); b=open('B.body').read()
i=a.index("set_option maxHeartbeats 2000000 in\nlemma core")
hdr=a[:a.index("lemma poly")]
c=a[i:]; j=c.index(":= by\n  have hself")
open('B.lean','w').write(hdr+c[:j]+":= by\n  sorry\n"+b+"\nend Swarm\n")
# C dev: B statements sorried
import re
hdr=a[:a.index("lemma poly")]
b2=b[:b.index("lemma sphere_ne")]
def st(name,end):
    i=b.index("lemma "+name); s=b[i:]; j=s.index(end); return s[:j]
c=open('C.body').read()
b3=b2+"lemma sphere_ne : (Metric.sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one\n\n"
b3+=st("exists_opt",":= by")+":= by\n  sorry\n\n"
b3+=st("inner3","\n\nlemma lf_quad")+"\n\n"
b3+=st("main_norm",":= by")+":= by\n  sorry\n"
open('Cdev.lean','w').write(hdr+b3+c+"\nend Swarm\n")
