from fractions import Fraction
d={(i,j):j-i for i in range(1,5) for j in range(i+1,5)}
print("Pf =", d[1,2]*d[3,4]-d[1,3]*d[2,4]+d[1,4]*d[2,3])
c={1:1,2:-2,3:1}
def br(i,j): # [x_j,x_i]=x_j x_i - x_i x_j = d_ij for i<j
    return 0 if i==j else (d[i,j] if i<j else -d[j,i])
for j in range(1,5): print(j, sum(c[i]*br(i,j) for i in c))
