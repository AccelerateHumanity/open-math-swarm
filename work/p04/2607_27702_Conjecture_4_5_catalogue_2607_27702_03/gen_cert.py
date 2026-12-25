# Generate a certificate that F_{<=K} M_Z is not contained in L_{NBAD} = sum_{|lambda|<=NBAD} Z g(lambda).
# Output JSON: f as integer combination of A_mu (|mu|<=NGOOD), f as rational comb. of E2^a E4^b E6^c (weight<=K),
# and a rational functional y on q^0..q^N with y(A_mu) in Z for |mu|<=NBAD but y(f) not in Z.
import sys, json, cypari2
pari = cypari2.Pari(); pari.allocatemem(2*10**9); pari.default('nbthreads',1)
K, NBAD, NGOOD, N = map(int, sys.argv[1:5])
pari(f"""N={N}; NM={NGOOD};""")
pari(f"""E2=1-24*sum(n=1,N,sigma(n)*q^n)+O(q^(N+1));""")
pari(f"""E4=1+240*sum(n=1,N,sigma(n,3)*q^n)+O(q^(N+1));""")
pari(f"""E6=1-504*sum(n=1,N,sigma(n,5)*q^n)+O(q^(N+1));""")
pari(f"""P=vector(NM+1,r,if(r==1,1+O(q^(N+1)),O(q^(N+1))));""")
pari(f"""for(n=1,N, x=q^n/(1-q^n)^2+O(q^(N+1)); forstep(r=min(NM,N),1,-1, P[r+1]+=x*P[r]));""")
pari(f"""A=vector(NM,r,P[r+1]);""")
pari(f"""vec(f)=vector(N+1,i,polcoeff(f,i-1,q));""")
pari(f"""parts(n)=my(L=List([[]])); for(m=1,n, forpart(p=m, listput(L,Vec(p)))); Vec(L);""")
pari(f"""gen(p)=my(f=1+O(q^(N+1))); for(i=1,#p,f*=A[p[i]]); vec(f);""")
pari(f"""PB=parts({NBAD}); PG=parts({NGOOD});""")
pari(f"""GB=matrix(N+1,#PB,i,j,0); for(j=1,#PB, my(v=gen(PB[j])); for(i=1,N+1,GB[i,j]=v[i]));""")
pari(f"""GG=matrix(N+1,#PG,i,j,0); for(j=1,#PG, my(v=gen(PG[j])); for(i=1,N+1,GG[i,j]=v[i]));""")
pari(f"""ML=List(); EX=List(); for(a=0,{K},for(b=0,{K},for(c=0,{K},if(2*a+4*b+6*c<={K},listput(ML,vec(E2^a*E4^b*E6^c)); listput(EX,[a,b,c])))));""")
pari(f"""Mk=matrix(N+1,#ML,i,j,ML[j][i]);""")
pari(f"""Sk=matrixqz(Mk,-2);""")
pari(f"""HB=mathnf(GB); RB=Vec(matindexrank(HB)[1]); HBs=matrix(#RB,#HB,i,j,HB[RB[i],j]);""")
pari(f"""X=matsolve(HBs, matrix(#RB,#Sk,i,j,Sk[RB[i],j]));""")
pari(f"""if(HB*X!=Sk, error("not in rational span"));""")
pari(f"""jbad=0; for(j=1,#Sk, if(denominator(X[,j])!=1, jbad=j; break));""")
pari(f"""if(jbad==0, error("contained"));""")
pari(f"""f=Sk[,jbad];""")
pari(f"""ibad=0; for(i=1,#X[,jbad], if(denominator(X[i,jbad])!=1, ibad=i; break));""")
pari(f"""Y=matsolve(HBs~, matid(#RB)[,ibad]); \\\\ row functional: Y~*HBs = e_ibad""")
pari(f"""y=vector(N+1,i,0); for(i=1,#RB, y[RB[i]]=Y[i]);""")
pari(f"""RG=Vec(matindexrank(GG)[1]); GGs=matrix(#RG,#GG,i,j,GG[RG[i],j]);""")

pari(f"""CB=Vec(matindexrank(GGs)[2]); Bm=matrix(#RG,#CB,i,j,GGs[i,CB[j]]); Xall=matsolve(Bm,GGs); xf=matsolve(Bm,vector(#RG,i,f[RG[i]])~); D=denominator(concat(Xall,xf)); print("D=",factor(D));""")
pari(f"""NB=setminus([1..#GG],Set(CB)); V=matrix(#CB,#NB,i,j,(D*Xall[i,NB[j]])%D); rhs=(D*xf)%D; cN=matsolvemod(V,D,rhs); if(type(cN)!="t_COL", error("f not in L_good")); cN=cN%D;""")
pari(f"""cA=vector(#GG,i,0)~; for(j=1,#NB,cA[NB[j]]=cN[j]); rem=D*xf-sum(j=1,#NB,cN[j]*D*Xall[,NB[j]]); for(i=1,#CB, if(denominator(rem[i]/D)!=1, error("nonint")); cA[CB[i]]=rem[i]/D); if(GG*cA!=f, error("bad comb"));""")

# coefficients of f in E-monomials: solve Mk c = f using independent rows
pari("RM=Vec(matindexrank(Mk)[1]); cE=matsolve(matrix(#RM,#Mk,i,j,Mk[RM[i],j]), vector(#RM,i,f[RM[i]])~); if(Mk*cE!=f, error(\"E comb\"))")
out = {
 "K":K, "NBAD":NBAD, "NGOOD":NGOOD, "N":N,
 "f_coeffs": [str(x) for x in pari("f")],
 "A_comb": [[[int(t) for t in pari(f"PG[{j+1}]")], str(pari(f"cA[{j+1}]"))] for j in range(int(pari("#PG"))) if str(pari(f"cA[{j+1}]"))!="0"],
 "E_comb": [[[int(t) for t in pari(f"EX[{j+1}]")], str(pari(f"cE[{j+1}]"))] for j in range(int(pari("#EX"))) if str(pari(f"cE[{j+1}]"))!="0"],
 "y": [str(x) for x in pari("y")],
 "y_of_f": str(pari("y*f")),
}
json.dump(out, open(sys.argv[5],'w'))
print("y(f) =", out["y_of_f"], " #A terms:", len(out["A_comb"]), " #E terms:", len(out["E_comb"]))
