import crown_local as c,time
for r,d in [(3,(5,5,5)),(4,(6,6,6,6)),(4,(5,6,6,7)),(4,(6,6,7,7)),(4,(7,7,7,7)),(5,(7,7,7,7,7)),(5,(9,9,9,9,9))]:
    t=time.time();print(r,d,c.local(r,d,60),round(time.time()-t,1),flush=True)
