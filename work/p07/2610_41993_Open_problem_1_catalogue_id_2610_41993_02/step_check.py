"""alpha*=1, phase I from t=0: measured t^(1+al)x at t=1e8 against al/Gamma(1-al) g/(1-g^2)^2, for decreasing step growth."""
import re
from math import gamma
src=open(__file__.replace('step_check','two_component_test')).read()
head=src[:src.index('def window')]; fn=src[src.index('def full'):src.index('print("(B)')]
al,g=.95,.998
print("predicted",al/gamma(1-al)*g/(1-g*g)**2)
for q in ('.02','.01','.005'):
    ns={}; exec(head+fn.replace('.02*(t-t0)',q+'*(t-t0)'),ns); print("growth",q); ns['full'](al,g,'eq1',1e8,1)
