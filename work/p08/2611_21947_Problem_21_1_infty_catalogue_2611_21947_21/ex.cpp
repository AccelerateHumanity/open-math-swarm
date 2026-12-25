#include <bits/stdc++.h>
using namespace std; typedef double D; mt19937_64 R;
int n; typedef vector<D> V;
bool inv(V a,V&b){ b.assign(n*n,0); for(int i=0;i<n;i++)b[i*n+i]=1;
 for(int c=0;c<n;c++){int p=c;for(int i=c;i<n;i++)if(fabs(a[i*n+c])>fabs(a[p*n+c]))p=i; if(fabs(a[p*n+c])<1e-6)return false;
  if(p!=c)for(int j=0;j<n;j++){swap(a[p*n+j],a[c*n+j]);swap(b[p*n+j],b[c*n+j]);}
  D q=1/a[c*n+c];for(int j=0;j<n;j++){a[c*n+j]*=q;b[c*n+j]*=q;}
  for(int i=0;i<n;i++)if(i!=c){D f=a[i*n+c];if(f)for(int j=0;j<n;j++){a[i*n+j]-=f*a[c*n+j];b[i*n+j]-=f*b[c*n+j];}}}
 return true;}
D cut=1e9;
__attribute__((target("avx2,fma"),optimize("O3","fast-math"))) D K(const V&b,D lim){ // max_v ||b v||_1
 alignas(32) float s[32]={0},c[32][32]={{0}}; for(int j=0;j<n;j++)for(int i=0;i<n;i++){c[j][i]=2*b[i*n+j];s[i]+=b[i*n+j];}
 unsigned v=0; float best=0; int nn=(n+7)/8*8;
 for(unsigned k=0;;){ float t=0; for(int i=0;i<nn;i++)t+=fabsf(s[i]); if(t>best){best=t; if(best>lim)return 1e9;}
  k++; if(k>>(n-1))break; int j=__builtin_ctz(k); if(v>>j&1){for(int i=0;i<nn;i++)s[i]+=c[j][i];}else{for(int i=0;i<nn;i++)s[i]-=c[j][i];} v^=1u<<j;}
 return best;}
int m,r,B;
struct P{V t;};
int np(){return r*r*m+2*r*B+B*B;}
V build(const V&t){V a(n*n);int o=r*r*m;
 for(int p=0;p<r;p++)for(int q=0;q<r;q++)for(int i=0;i<m;i++)for(int j=0;j<m;j++)a[(p*m+i)*n+q*m+j]=t[(p*r+q)*m+(i-j+m)%m];
 for(int p=0;p<r;p++)for(int b=0;b<B;b++)for(int i=0;i<m;i++){a[(p*m+i)*n+r*m+b]=t[o+p*B+b];a[(r*m+b)*n+p*m+i]=t[o+r*B+p*B+b];}
 for(int b=0;b<B;b++)for(int c=0;c<B;c++)a[(r*m+b)*n+r*m+c]=t[o+2*r*B+b*B+c]; return a;}
D val(const V&t,D lim){V a=build(t),b;D mx=0;for(D x:a)mx=max(mx,fabs(x));if(mx==0||!inv(a,b))return 1e9;for(D&x:b)x*=mx;
 D f=0;for(D x:b)f+=x*x; if(f>4*n)return 1e9; return K(b,lim);}
int main(int c,char**v){n=atoi(v[1]);double T=atof(v[2]);R.seed(atoi(v[3]));int q=atoi(v[4]);D glob=1e9;auto t0=chrono::steady_clock::now();
 auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 vector<array<int,3>>cf;for(int b=0;b<=2;b++)for(int mm=2;mm<=n;mm++)if((n-b)%mm==0&&(n-b)/mm+b<=4){int rr=(n-b)/mm;cf.push_back({mm,rr,b});}
 while(el()<T){auto x=cf[R()%cf.size()];m=x[0];r=x[1];B=x[2];int N=np();V t(N);D cur=1e9;
  for(int tr=0;tr<200;tr++){V u(N);for(D&y:u)y=(R()&1)?q:-q; if(R()%2)for(D&y:u)if(R()%6==0)y=(int)(R()%(2*q+1))-q; D w=val(u,min(cur,1.5*sqrt(n)));if(w<cur){cur=w;t=u;}}
  if(cur>1e8)continue; int fail=0;
  while(fail<40*N/ (n>17?4:1)&&el()<T){V u=t;int k=1+(R()%3==0);while(k--)u[R()%N]=(int)(R()%(2*q+1))-q; if(R()%3==0){u=t;int i=R()%N;D&y=u[i];y=max<D>(-q,min<D>(q,y+(R()&1?1:-1)));}
   D w=val(u,cur+1e-6); if(w<=cur+1e-7){if(w<cur-1e-5)fail=0;else fail++;cur=min(w,1e9);t=u;}else fail++;}
  if(cur<glob-1e-6){glob=cur;printf("n=%d K=%.5f ratio %.5f (m=%d r=%d b=%d q=%d) t=",n,cur,cur/sqrt(n),m,r,B,q);for(D y:t)printf("%d ",(int)y);puts("");fflush(stdout);}
 }}
