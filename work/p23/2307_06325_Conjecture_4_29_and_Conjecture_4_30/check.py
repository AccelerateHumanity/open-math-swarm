# Exhaustive check of Conjectures 4.29/4.30 of arXiv:2307.06325 using the recurrence
# E_0=E_1=1, E_n = E_{n-1} - x E_{n-2} over F_p, plus verification of the period p(p^2-1).
def seqs(p, N):
    out = []
    for x in range(p):
        a, b = 1, 1
        s = [1]
        for n in range(1, N):
            s.append(b); a, b = b, (b - x*a) % p
        out.append(s)
    return out
for p in [5, 7, 11, 13]:
    M = p*(p*p-1)
    S = seqs(p, M+2)
    assert all(S[x][M] == S[x][0] and S[x][M+1] == S[x][1] for x in range(p))
    res = [n for n in range(M) if len({S[x][n] for x in range(p)}) == p]
    print(p, M, res)
