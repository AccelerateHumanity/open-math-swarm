"""Independent check of the counterexample against Definition 2.2 of arXiv:2501.04676.
A(n)=c(n) I with c(n)=e^{a(n)}; everything reduces to integer exponents.
Two switches: s=0 (used in Lean) and s=-1 (as printed in Example 2.12)."""
import sympy as sp
P=sp.Matrix([[1,0],[0,0]]); Q=sp.Matrix([[1,0],[1,0]]); I=sp.eye(2)
assert P*P==P and Q*Q==Q and P*Q==P and Q*P==Q and P*Q!=Q*P
assert len(sp.Matrix.vstack(P-I,Q).nullspace())==0   # im P meets ker Q in 0
assert len(sp.Matrix.vstack(Q-I,P).nullspace())==0   # im Q meets ker P in 0
N=80
for s in (0,-1):
    a=lambda n: 1 if n<s else -1
    X={0:0}
    for n in range(N): X[n+1]=X[n]+a(n)
    for n in range(0,-N,-1): X[n-1]=X[n]-a(n-1)
    # exponent of Phi(k,n) is X[k]-X[n]; bound exponent: -|k-n| + 2|n| + log K0
    worst=max(X[k]-X[n]+abs(k-n)-2*abs(n) for k in X for n in X)
    print("switch",s,"X(n)=-|n|:",all(X[n]==-abs(n) for n in X),"needed extra log K:",worst)
