from matroidB import run
for sg in [(1,1),(1,-1)]:
    run(7,sg,2,200,'deg');run(9,sg,3,200,'deg')
for sg in [(1,1,1),(1,1,-1),(1,-1,1),(1,-1,-1)]:
    run(7,sg,2,200,'deg');run(8,sg,2,100,'deg');run(11,sg,3,50,'deg')
