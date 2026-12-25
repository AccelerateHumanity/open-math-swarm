# Numerical sanity checks for the proof of Conjecture 1(1) of arXiv 2609.33111.
import mpmath as mp
mp.mp.dps = 30
def F(s, z): return mp.zeta(s)*mp.exp(z*s) - s

# Case A (Im z != 0): Rouche centres s_k = (2 pi i k + log(2 pi i k / z))/z, refine by Newton.
print("Case A")
for z in [1j, 1+1j, -1+0.5j, -2-1j, 0.3j, -5+0.01j]:
    z = mp.mpc(z); b = mp.im(z)
    for k in [5, 20, 80]:
        kk = k if b > 0 else -k
        w0 = 2j*mp.pi*kk + mp.log(2j*mp.pi*kk/z)
        w = mp.findroot(lambda w: mp.exp(w) - w/z, w0)
        sk = w/z
        r = 1/(2*abs(z))
        phi = mp.findroot(lambda s: F(s, z), sk)
        print(f"z={complex(z)} k={kk} |w-w0|={float(abs(w-w0)):.3f} Re s_k={float(mp.re(sk)):.2f} Im s_k={float(mp.im(sk)):.2f} |phi-s_k|={float(abs(phi-sk)):.2e} (r={float(r):.2f}) |F(phi)|={float(abs(F(phi,z))):.1e}")

# Case B (z real): argument principle count on [-2,3]x[T1,T2] vs main term
print("Case B")
def count(z, T1, T2, n=6000):
    pts = [mp.mpc(-2, T1), mp.mpc(3, T1), mp.mpc(3, T2), mp.mpc(-2, T2), mp.mpc(-2, T1)]
    tot = 0
    for a, b in zip(pts, pts[1:]):
        L = abs(b-a); m = int(n*L/(2*(T2-T1)+10)) + 200
        prev = F(a, z)
        for j in range(1, m+1):
            cur = F(a + (b-a)*j/m, z)
            tot += mp.arg(cur/prev); prev = cur
    return tot/(2*mp.pi)
for z in [0, -1, 1, 2, -3]:
    T1, T2 = 100, 150
    N = count(z, T1, T2)
    main = (T2*mp.log(T2/(2*mp.pi*mp.e)) - T1*mp.log(T1/(2*mp.pi*mp.e)) - z*(T2-T1))/(2*mp.pi)
    print(f"z={z}: N={float(N):.3f}  main term={float(main):.2f}")
