# Numerical sanity check of  d_B(alpha_r, alpha_s) <= int_0^{2pi} |E_s - E_r|  along the linear
# homotopy S_t = (1-t) S_r + t S_s, for a few polygons and a half-disc like curve.
import numpy as np
def E(r, x): return .5 + x/(2*np.pi) + np.arctan(r*np.sin(x)/(1-r*np.cos(x)))/np.pi
def curve(S, phi, qs):
    th = np.interp(qs, S, phi)                      # inverse of S
    v = np.exp(1j*th); dq = qs[1]-qs[0]
    return np.concatenate([[0], np.cumsum((v[1:]+v[:-1])/2*dq)])
def test(name, angles, w, r, s):
    phi = np.linspace(-2*np.pi, 4*np.pi, 200001)
    Sr = sum(wi*E(r, phi-a) for a, wi in zip(angles, w))
    Ss = sum(wi*E(s, phi-a) for a, wi in zip(angles, w))
    qs = np.linspace(0, 1, 20001)
    T = np.linspace(0, 1, 41)
    cs = [curve((1-t)*Sr+t*Ss, phi, qs) for t in T]
    length = sum(abs(cs[i+1]-cs[i]).max() for i in range(len(T)-1))
    x = np.linspace(0, 2*np.pi, 400001)[1:-1]
    L1 = abs(E(s, x)-E(r, x)).mean()*2*np.pi
    print(f"{name:10s} r={r} s={s} closing={max(abs(c[-1]) for c in cs):.1e} "
          f"homotopy length={length:.5f} bound={L1:.5f} ok={length <= L1+1e-4}")
pi = np.pi
C = np.array([0, 3, 1+2j]); e = np.roll(C, -1)-C
shapes = {
 "square": ([0, pi/2, pi, 3*pi/2], [.25]*4),
 "segment-ish": ([0, pi/2, pi, 3*pi/2], [.49, .01, .49, .01]),
 "triangle": (list(np.unwrap(np.angle(e))), list(abs(e)/abs(e).sum())),
 "half-disc": ([0]+list(pi*(np.arange(200)+.5)/200),
               [2/(2+pi)]+[pi/(2+pi)/200]*200),
}
# half-disc: arc directions pi/2..3pi/2 with the diameter in direction -pi/2 (rotated by pi/2)
a = pi*(np.arange(200)+.5)/200
arc = np.full(200, 1/200.); d = abs((arc*np.exp(1j*a)).sum())
shapes["half-disc"] = (list(a)+[3*pi/2], list(arc/(1+d))+[d/(1+d)])
for n, (an, w) in shapes.items():
    for r, s in [(.5, .9), (.9, .99)]:
        test(n, an, w, r, s)
