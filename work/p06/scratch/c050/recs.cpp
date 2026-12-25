// E[#records], E[FS] and record profile for smooth, boolean, maximal Levi-spherical, 3412-av, 2143-av permutations
#include <bits/stdc++.h>
using namespace std; typedef vector<int> V;
map<unsigned,double> M; 
double FS(unsigned u,unsigned v,int n){int fu=1,fv=1;for(int j=0;j<n;j++){if(u>>j&1)fu=j+1;if(v>>j&1)fv=j+1;}int b=0;for(int i=1;i<=1+max(fu,fv);i++)b=max(b,__builtin_popcount(u>>(i-1))+__builtin_popcount(v>>(i-1))+i-1);return b;}
void report(const char*s,int n){double t=0,r=0;vector<double>p(n);for(auto&x:M){t+=x.second;for(int j=0;j<n;j++)if(!(x.first>>j&1)){r+=x.second;p[j]+=x.second;}}
 double e=-1;if(M.size()<6000){e=0;for(auto&a:M)for(auto&b:M)e+=a.second*b.second*FS(a.first,b.first,n);e/=t*t;}
 printf("%s n=%d count=%.0f E[rec]=%.6f E[FS]=%.5f prof:",s,n,t,r/t,e);for(double x:p)printf(" %.3f",x/t);puts("");fflush(stdout);}
unsigned mask(const V&w){int m=-1;unsigned r=0;for(size_t i=0;i<w.size();i++){if(w[i]<m)r|=1u<<i;m=max(m,w[i]);}return r;}
bool has(const V&w,const char*P){ // pattern of length 3/4 using last element
 int n=w.size(),k=strlen(P);if(n<k)return false;int x=w[n-1];
 if(k==3){for(int i=0;i<n-1;i++)for(int j=i+1;j<n-1;j++){int a[3]={w[i],w[j],x};bool ok=1;for(int p=0;p<3&&ok;p++)for(int q=p+1;q<3;q++)if((a[p]<a[q])!=(P[p]<P[q])){ok=0;break;}if(ok)return 1;}return 0;}
 for(int i=0;i<n-1;i++){if((w[i]<x)!=(P[0]<P[3]))continue;for(int j=i+1;j<n-1;j++){if((w[j]<x)!=(P[1]<P[3])||(w[i]<w[j])!=(P[0]<P[1]))continue;for(int l=j+1;l<n-1;l++)if((w[l]<x)==(P[2]<P[3])&&(w[i]<w[l])==(P[0]<P[2])&&(w[j]<w[l])==(P[1]<P[2]))return 1;}}return 0;}
void rec(V&w,int n,vector<const char*>&P,function<void(const V&)>f){if((int)w.size()==n){f(w);return;}int k=w.size();for(int x=0;x<=k;x++){V z=w;for(int&y:z)if(y>=x)y++;z.push_back(x);bool ok=1;for(auto p:P)if(has(z,p)){ok=0;break;}if(ok)rec(z,n,P,f);}}
int main(){auto run=[&](const char*s,vector<const char*>P,int N){for(int n=3;n<=N;n++){M.clear();V w;rec(w,n,P,[&](const V&a){M[mask(a)]++;});report(s,n);}};
 run("smooth",{"3412","4231"},11);run("boolean",{"321","3412"},13);
 vector<const char*>B={"321","3412"};
 for(int n=3;n<=11;n++){M.clear();V w;rec(w,n,B,[&](const V&b){V inv(n);for(int i=0;i<n;i++)inv[b[i]]=i;unsigned D=0;for(int i=0;i+1<n;i++)if(inv[i]>inv[i+1])D|=1u<<i;
  for(unsigned I=0;I<(1u<<(n-1));I++){if(I&D)continue;V m(n);int s=0;while(s<n){int e=s;while(e<n-1&&(I>>e&1))e++;for(int i=s;i<=e;i++)m[i]=s+e-i;s=e+1;}
   V z(n),zi(n);for(int i=0;i<n;i++){z[i]=m[b[i]];zi[z[i]]=i;}unsigned E=0;for(int i=0;i+1<n;i++)if(zi[i]>zi[i+1])E|=1u<<i;if(E==I)M[mask(z)]++;}});report("levi",n);}
 run("covex",{"3412"},10);run("vex",{"2143"},10);}
