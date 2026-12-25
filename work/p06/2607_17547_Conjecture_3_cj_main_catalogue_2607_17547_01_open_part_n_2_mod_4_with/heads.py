# Delta-tables of the head rows. dX(a,b) for rows 0..10 is the head of the paper's X_n (eq. 11).
def dX(a,b):
    d=b-a
    if a in(0,4) and d in(1,5,8): return 3
    if a in(0,1) and b>10 and b%2==1: return 2
    if a in(4,5) and b%2==1 and b not in(5,7,9,11,13): return 2
    if a in(1,5) and d in(3,6,8): return 2
    if a==8 and b!=13 and b%2==1: return 2
    if a in(1,5) and d in(0,1,2,5): return 1
    if (a,b) in((0,4),(2,3),(4,8),(6,7),(8,13),(8,14),(9,13)): return 1
    if a in(2,6) and d in(0,4,7): return -1
    if a in(3,7) and d in(1,2,5,6) or (a,b)==(9,14): return -1
    if a in(2,3) and b!=9 and b%2==1 and (a,b) not in((2,3),(2,7),(3,5)): return -2
    if a in(6,7) and b!=13 and b%2==1 and (a,b) not in((6,7),(6,11),(7,9)): return -2
    if a==10 and b%2==1: return -2
    if a in(2,6) and d in(2,6): return -2
    return 0
def latin(rows,n,h):
    # rows: function delta, h head rows; checks rows are perms and columns permute
    for a in range(h):
        if len({(a+b+rows(a,b))%n for b in range(n)})<n: return False,('row',a)
    for b in range(n):
        if {(a+rows(a,b))%n for a in range(h)}!=set(range(h)): return False,('col',b)
    return True,None
if __name__=='__main__':
    for n in range(26,60,2): print(n,latin(dX,n,11),latin(dX,n,8))
    for a in range(11): print(a,[dX(a,b) for b in range(28)])
