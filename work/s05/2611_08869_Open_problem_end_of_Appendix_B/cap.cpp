// D_{C,O}: forced recursion on contractions; tests capacity a_{t+1} D_{C+e,O}(A) <= D_{C,O}(A), all s, all C,O,A,e
#include <bits/stdc++.h>
using namespace std; typedef long double T;
int n; vector<int> rk; mt19937 g(1);
int pw4[13];
double test(int s,bool verbose){ // returns min slack ratio
  int F=1<<n; static vector<T> D; D.assign(pw4[n],0); // digit 0 none,1 C,2 O\A,3 A
  static vector<int> b1; if((int)b1.size()!=F){b1.assign(F,0);for(int m=0;m<F;m++)for(int i=0;i<n;i++)if(m>>i&1)b1[m]+=pw4[i];}
  vector<int> om(F);iota(om.begin(),om.end(),0);sort(om.begin(),om.end(),[](int a,int b){return __builtin_popcount(a)<__builtin_popcount(b);});
  double worst=1e9;
  for(int O:om){int t=__builtin_popcount(O);int R=(F-1)&~O;
    for(int C=R;;C=(C-1)&R){ int base=b1[C]+2*b1[O];
      if(t<=s) D[base]=1; else{ T a=(T)s/(t-1);
        for(int A=O;;A=(A-1)&O){ T v=0;
          for(int e=0;e<n;e++) if(O>>e&1){ int low=C|(O&((1<<e)-1)); bool el=rk[low|1<<e]>rk[low];
            int O2=O^(1<<e);
            if(!(A>>e&1)){ v+=D[b1[C]+2*b1[O2]+b1[A]]; if(el) v-=a*D[b1[C|1<<e]+2*b1[O2]+b1[A]]; }
            else if(el) v+=a*D[b1[C|1<<e]+2*b1[O2]+b1[A^(1<<e)]];
          }
          D[base+b1[A]]=v/t; if(!A)break; } }
      if(!C)break; }
    if(t>=s&&t<n){T a=(T)s/t; for(int C=R;;C=(C-1)&R){
      for(int e=0;e<n;e++) if((R&~C)>>e&1 && rk[C|1<<e]>rk[C]) for(int A=O;;A=(A-1)&O){
        T x=D[b1[C]+2*b1[O]+b1[A]],y=a*D[b1[C|1<<e]+2*b1[O]+b1[A]];
        if(y<-1e-13||x<-1e-13) worst=min(worst,-1.0); else if(y>1e-13) worst=min(worst,(double)(x/y));
        if(!A)break;}
      if(!C)break;} } }
  return worst; }
void linear(int r,int q){ vector<vector<int>> v(n,vector<int>(r)); for(auto&x:v)for(auto&y:x)y=g()%q;
  rk.assign(1<<n,0); for(int m=0;m<1<<n;m++){ vector<vector<int>> M; for(int i=0;i<n;i++)if(m>>i&1)M.push_back(v[i]); int k=0;
   for(int c=0;c<r;c++){int p=-1;for(int i=k;i<(int)M.size();i++)if(M[i][c]){p=i;break;} if(p<0)continue; swap(M[p],M[k]); int inv=1;while(inv*M[k][c]%q!=1)inv++; for(int j=0;j<r;j++)M[k][j]=M[k][j]*inv%q; for(int i=0;i<(int)M.size();i++)if(i!=k){int f=M[i][c];for(int j=0;j<r;j++)M[i][j]=((M[i][j]-f*M[k][j])%q+q)%q;} k++;} rk[m]=k;}}
void frombases(set<int> nb,int r){ rk.assign(1<<n,0); for(int m=0;m<1<<n;m++){int c=__builtin_popcount(m);int b=min(c,r); if(c==r&&nb.count(m))b=r-1; rk[m]=b;} }
void sparsepav(int r){ set<int> nb; for(int it=0;it<400;it++){int m=0;while(__builtin_popcount(m)<r)m|=1<<(g()%n); bool ok=true; for(int x:nb)if(__builtin_popcount(x&m)>=r-1)ok=false; if(ok)nb.insert(m);} frombases(nb,r);}
void vamos(){ vector<int>p(n);iota(p.begin(),p.end(),0);shuffle(p.begin(),p.end(),g); auto f=[&](int a,int b,int c,int d){return 1<<p[a]|1<<p[b]|1<<p[c]|1<<p[d];};
 frombases({f(0,1,2,3),f(0,1,4,5),f(0,1,6,7),f(2,3,4,5),f(2,3,6,7)},4);}
int main(int c,char**v){ n=atoi(v[1]);int N=atoi(v[2]);string k=v[3];g.seed(c>4?atoi(v[4]):1);pw4[0]=1;for(int i=1;i<13;i++)pw4[i]=4*pw4[i-1];
 vector<double> w(n,1e9); for(int it=0;it<N;it++){ if(k=="lin"){int qs[]={2,3,5,7};linear(1+g()%(n-1),qs[g()%4]);} else if(k=="vam")vamos(); else sparsepav(2+g()%(n-3));
  for(int s=1;s<n;s++)w[s]=min(w[s],test(s,0)); }
 printf("%s n=%d N=%d:",k.c_str(),n,N);for(int s=1;s<n;s++)printf(" s%d %.6f",s,w[s]);puts("");}
