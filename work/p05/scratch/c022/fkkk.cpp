// FKKK: Cov(f,g) >= 4 sum |S| fh^2 gh^2 : exhaustive n<=5, annealing n=6,7
#include <bits/stdc++.h>
using namespace std; typedef vector<double> V;
V four(const vector<int>&f,int n){int N=1<<n;V a(f.begin(),f.end());for(int b=0;b<n;b++)for(int i=0;i<N;i++)if(!(i>>b&1)){double x=a[i],y=a[i|1<<b];a[i]=x+y;a[i|1<<b]=x-y;}for(auto&x:a)x/=N;return a;}
double margin(const V&a,const V&b,int N,double&cov){double c=0,s=0;for(int S=1;S<N;S++){double p=a[S]*b[S];c+=p;s+=__builtin_popcount(S)*p*p;}cov=c;return c-4*s;}
int main(){
 vector<vector<int>> cur={{0},{1}};
 for(int n=1;n<=5;n++){vector<vector<int>> nx;for(auto&a:cur)for(auto&b:cur){bool ok=1;for(size_t i=0;i<a.size();i++)if(a[i]>b[i]){ok=0;break;}if(ok){auto c=a;c.insert(c.end(),b.begin(),b.end());nx.push_back(c);}}
  cur=nx;vector<V> F;for(auto&f:cur)F.push_back(four(f,n));double best=1e9,br=1e9;int N=1<<n;long eq=0;
  for(size_t i=0;i<F.size();i++)for(size_t j=i;j<F.size();j++){double c;double m=margin(F[i],F[j],N,c);if(c>1e-9){best=min(best,m);br=min(br,m/c);if(m<1e-12)eq++;}}
  printf("n=%d funcs=%zu minmargin=%g minratio=%g eqpairs=%ld\n",n,F.size(),best,br,eq);fflush(stdout);}
 mt19937 R(1);uniform_real_distribution<double>U(0,1);
 for(int n=6;n<=7;n++){int N=1<<n;double gb=1e9;for(int rs=0;rs<40;rs++){vector<int>f[2];for(int t=0;t<2;t++){f[t].assign(N,0);int k=1+R()%n;for(int i=0;i<N;i++)f[t][i]=__builtin_popcount(i)>=k;}
   V a[2]={four(f[0],n),four(f[1],n)};double c;double m=margin(a[0],a[1],N,c);double e=m/max(c,1e-12);int IT=60000;for(int it=0;it<IT;it++){double T=.05*(1-(double)it/IT)+1e-5;int t=R()%2,i=R()%N;bool ok=1;for(int b=0;b<n;b++){int j=i^(1<<b);if(f[t][i]){if(!(i>>b&1)?0:f[t][j])ok=0;}else if(!(i>>b&1)&&!f[t][j])ok=0;}if(!ok)continue;f[t][i]^=1;V o=a[t];a[t]=four(f[t],n);m=margin(a[0],a[1],N,c);if(c<1e-9){f[t][i]^=1;a[t]=o;continue;}double q=m/c;if(q<=e||U(R)<exp((e-q)/T)){e=q;}else{f[t][i]^=1;a[t]=o;}}
   gb=min(gb,e);}printf("n=%d anneal best ratio %g\n",n,gb);fflush(stdout);}
}
