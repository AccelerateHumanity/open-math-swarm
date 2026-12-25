"""Sanity check (S_3, chart U_{-1} of the paper): with the Lean condition Represents
(f*h - xi(h) in (h)), the elements nu1*xi_i of Lemma 5.2 lie in F(U), and the
paper's D_nu1, D_nu2 of Lemma 5.1 are both in F(U) and standard combinations."""
from sympy import *
n1,n2=symbols('n1 n2')
z12=n1*n2; z13=n1*(1-n2); z23=z13-z12
J=Matrix([z12,z13]).jacobian([n1,n2]).inv()   # d(n1,n2)/d(z12,z13)
# vector field a*d_z12+b*d_z13 -> components in (n1,n2)
def vf(a,b): return [simplify(x) for x in (J*Matrix([a,b]))]
al={'12':z12,'13':z13,'23':z23}
pair={'12':lambda a,b:a,'13':lambda a,b:b,'23':lambda a,b:b-a}
h={'12':n2,'13':n2-1,'23':n2-Rational(1,2)}
def check(a,b,name):
    xi=vf(a,b)
    print(name,'xi =',xi, 'polynomial:',all(fraction(together(x))[1].is_number for x in xi))
    for s in h:
        f=simplify(pair[s](a,b)/al[s])        # -eps(s)=+1
        q=simplify((f*h[s]-(xi[0]*diff(h[s],n1)+xi[1]*diff(h[s],n2)))/h[s])
        print('  s',s,'f =',factor(f),' (f h - xi h)/h =',q,' regular:',fraction(together(q))[1].is_number)
check(n1,n1,'nu1*xi_1'); check(-n1,0,'nu1*xi_2'); check(0,-n1,'nu1*xi_3')
check(z12,z13,'D_nu1 (Euler)'); check(n1,-n1,'D_nu2')
