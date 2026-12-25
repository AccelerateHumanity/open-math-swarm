// Independent floating-point checks (long double). Nothing here is used by the proof.
#include <bits/stdc++.h>
using namespace std; typedef long double D;
D F(D m,D s,D t){ if(m<=s+t) return 0; D g=m*m,p=s*s,q=t*t;
  D r=sqrtl((m-s-t)*(m+s+t)*(m-s+t)*(m+s-t)); D B=g+p-q,C=g+q-p;
  D v=r; if(s>0) v-=p*2*logl((B+r)/(2*m*s)); if(t>0) v-=q*2*logl((C+r)/(2*m*t)); return v;}
D P(D s,D t){ D l=s+t,h=l+2; for(int i=0;i<75;i++){D m=(l+h)/2; (F(m,s,t)<1?l:h)=m;} return (l+h)/2;}
D quad(D m,D s,D t){ int n=2000000; D v=0; for(int i=0;i<n;i++){D x=(i+.5L)/n; v+=max((D)0,m*m-s*s/x-t*t/(1-x));} return v/n;}
D val(vector<int> w){ if(w.empty()) return 0; vector<int> L,R; for(size_t i=1;i<w.size();i++) (w[i]<w[0]?L:R).push_back(w[i]); return P(val(L),val(R));}
int main(){
  D e=0; for(auto z:vector<array<D,2>>{{0,0},{1,0},{1,2},{3,5},{.2,7}}){D m=P(z[0],z[1]); e=max(e,fabsl(quad(m,z[0],z[1])-1));}
  printf("closed form of F against midpoint quadrature: max error %.2Le\n",e);
  mt19937_64 R(1); auto U=[&](D a,D b){return a+(b-a)*(R()>>11)/(D)(1ull<<53);};
  D w1=9,w2=9; for(int i=0;i<300000;i++){ D s=i%5?U(0,20):U(0,.5),t=i%3?U(0,40):U(0,1),r=U(0,3);
    D p=P(s,t); w1=min(w1,p+r-P(s,t+r)); D a=0,b=20; for(int k=0;k<70;k++){D u=(a+b)/2;(s*s*(sinhl(2*u)-2*u)<1?a:b)=u;}
    if(s>1e-3) w2=min(w2,p-t-s*coshl(a)); }
  printf("Lemma 1 min slack %.3Le, Lemma 2 min slack %.3Le (300000 random points)\n",w1,w2);
  int K=20001; vector<D> S(K); S[1]=1; for(int k=2;k<K;k++) S[k]=P(1,S[k-2]);
  D mx=-9; for(int k=0;k+3<2000;k++) mx=max(mx,(S[k+3]-S[k+1])-(S[k+2]-S[k])); printf("(D_k mono, k<2000) max D_{k+1}-D_k %.3Le\n",mx);
  int T=1200; D w=9; int bj=0,bn=0; for(int j=0;j<T;j++) if(j!=1) for(int n=j;j+n+1<=T;n++){ if(j==0&&n<2)continue; D x=P(S[j],S[n])-S[j+n+1]; if(x<w){w=x;bj=j;bn=n;}}
  printf("key inequality, all j<=n, j+n+1<=%d: min P(S_j,S_n)-S_{j+n+1} = %.6Lf at (%d,%d)\n",T,w,bj,bn);
  for(int k=1;k<=9;k++){ vector<int> p(k); iota(p.begin(),p.end(),0); D m=1e9; long c=0,tot=0; do{D v=val(p); tot++; if(v<m-1e-12L){m=v;c=1;} else if(v<m+1e-12L) c++;}while(next_permutation(p.begin(),p.end()));
    vector<int> a; for(int i=0;i<k;i+=2){ if(i+1<k){a.push_back(i+1);a.push_back(i);} else a.push_back(i);}
    printf("k=%d perms=%ld min beta=%.10Lf beta(Alt)=%.10Lf minimisers=%ld\n",k,tot,m*m,val(a)*val(a),c); }
  D a=0,b=2; for(int k=0;k<70;k++){D u=(a+b)/2;(sinhl(2*u)-2*u<1?a:b)=u;} D c=coshl(a)*coshl(a)/4;
  D mn=9,ax=0; for(int i=1;i<2000000;i++){D x=i/2000000.L,v=(1+x)*(1-logl(x))/(8*(1-x)); if(v<mn){mn=v;ax=x;}}
  printf("u=%.9Lf cosh^2(u)/4=%.10Lf grid min=%.10Lf at x=%.6Lf (e^{-2u}=%.6Lf)\n",a,c,mn,ax,expl(-2*a));
  for(int k:{100,1000,20000}) printf("beta(Alt_%d)/k^2=%.7Lf  D=%.7Lf cosh u=%.7Lf\n",k,S[k]*S[k]/k/k,S[k]-S[k-2],coshl(a));
}
