from seymour import run
for t,u in [(6,6),(6,5),(7,6),(5,5),(8,8),(5,3)]:
    for d in (7,8): run(d,2,[d-1,t,u],110)
