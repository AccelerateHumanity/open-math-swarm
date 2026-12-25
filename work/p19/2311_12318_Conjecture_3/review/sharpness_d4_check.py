"""d=4: the write-up's sharpness example H=4Z_N is not hitting; H={v_3 odd} u {0 mod 9^j} is, density -> 1/4."""
def hits(H,N): return all(x in H or 2*x%N in H or 3*x%N in H for x in range(N))
for N in (4,8,12,40): print("H=4Z_N, N",N,"hitting:",hits(set(range(0,N,4)),N),"(x=1 gives {1,2,3})")
def v3(n):
    c=0
    while n%3==0: n//=3; c+=1
    return c
for j in range(1,6):
    N=4*9**j; H={n for n in range(N) if n%9**j==0 or v3(n)%2==1}
    assert hits(H,N) and 4*len(H)==N+12; print("N",N,"|H|",len(H),"N/4",N//4,len(H)/N)
