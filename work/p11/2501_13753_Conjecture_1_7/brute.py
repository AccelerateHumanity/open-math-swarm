"""Direct enumeration of hooks in odd partitions; independent of any generating function."""
def odd_parts(n, m):
    if n == 0: yield (); return
    for p in range(min(n, m), 0, -1):
        if p % 2:
            for r in odd_parts(n-p, p): yield (p,)+r
def table(N):
    b = [[0]*(N+2) for _ in range(N+1)]
    for n in range(N+1):
        for lam in odd_parts(n, n):
            conj = [sum(1 for x in lam if x > j) for j in range(lam[0] if lam else 0)]
            for i, x in enumerate(lam):
                for j in range(x): b[n][x-j+conj[j]-i-1] += 1
    return b
if __name__ == "__main__":
    b = table(46)
    print("b_10(13), b_11(13) =", b[13][10], b[13][11])
    for k in range(4, 34, 2):
        print(k, [n for n in range(47) if b[n][k] < b[n][k+1]], "(n<=46)")
    for k in range(4, 42, 2):
        assert b[k+3][k] == 5 and b[k+3][k+1] == k//2+1
    print("b_k(k+3)=5, b_{k+1}(k+3)=k/2+1: ok for even 4<=k<=40")
