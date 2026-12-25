// anneal over numerical semigroups (generator sets) minimising slack of conj:sigma or R/n of conj:R
#include <bits/stdc++.h>
using namespace std; mt19937_64 rg;
struct I{int e,t;long n,sig,sl,R,F,g;vector<int> gens;bool ok;};
I inv(int m,vector<int> g){I r;r.ok=0;sort(g.begin(),g.end());g.erase(unique(g.begin(),g.end()),g.end());
 vector<int> d(m,1<<28),h;d[0]=0;
 for(int x:g){ if(d[x%m]<=x) continue; h.push_back(x); int s=x%m,q=__gcd(s,m); for(int a=0;a<q;a++){int b=a,z=a;for(int i=0;i<m/q;i++){if(d[z]<d[b])b=z;z=(z+s)%m;} if(d[b]>=1<<28)continue;int p=b;for(int i=0;i<m/q;i++){int y=(p+s)%m;d[y]=min(d[y],d[p]+x);p=y;}}}
 for(int x:d)if(x>=1<<28)return r;
 vector<int> pf;for(int i=0;i<m;i++){bool ok=1;for(int x:h)if(d[(i+x)%m]==d[i]+x){ok=0;break;}if(ok)pf.push_back(d[i]-m);}
 sort(pf.begin(),pf.end());r.e=h.size()+1;r.t=pf.size();vector<long> la;for(int f:pf){long s=0;for(int x:d)if(x<f)s+=(f-x)/m+1;la.push_back(s);}
 r.n=la.back();r.sig=0;long L=0;r.g=0;for(long l:la){r.sig+=r.n-l;L+=l;}for(int x:d)r.g+=x/m;r.sl=r.e-1+r.sig-r.t;r.R=L-r.g;for(int i=0;i<r.t+1-r.e;i++)r.R-=la[i];r.F=pf.back();r.gens=h;r.ok=1;return r;}
int main(int c,char**v){int mode=atoi(v[1]);double T=atof(v[2]);int M=atoi(v[3]);rg.seed(atoi(v[4]));auto t0=chrono::steady_clock::now();map<int,int> best;double br=9;
 auto sc=[&](I&r)->double{if(!r.ok)return 1e9;int x=r.t-r.e+1;if(x<1)return 50-x*2;return mode?20.0*r.R/r.n: r.sl*1.0-0.7*x;};
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<T){int m=6+rg()%(M-6);int k=3+rg()%8;vector<int> g;for(int i=0;i<k;i++)g.push_back(m+1+rg()%(m*(1+rg()%2)));
  I cur=inv(m,g);double s=sc(cur);for(int it=0;it<3000;it++){double tmp=3.0*(1-it/3000.0)+0.05;int m2=m;auto h=g;int o=rg()%8;if(o==0&&h.size()<14)h.push_back(m+1+rg()%(2*m));else if(o==1&&h.size()>3)h.erase(h.begin()+rg()%h.size());else if(o==2){int q=(rg()%2)?1:-1;m2+=q;if(m2<5||m2>M)continue;if(rg()%2)for(int&x:h)x+=q;}else if(o<5)h[rg()%h.size()]=m+1+rg()%(2*m);else h[rg()%h.size()]+=(int)(rg()%5)-2;
   bool b=0;for(int x:h)if(x<=m2)b=1;if(b)continue;I n=inv(m2,h);double z=sc(n);
   if(n.ok&&n.t>=n.e){int x=n.t-n.e+1;bool p=0;if(!mode&&n.sl<=0&&(n.sl<0||!best[x])){best[x]=1;p=1;}if(n.R<0)p=1;if(mode&&(double)n.R/n.n<br-1e-9){br=(double)n.R/n.n;p=1;}
    if(p){printf("m=%d e=%d t=%d n=%ld sig=%ld slack=%ld R=%ld F=%ld g=%ld:",m2,n.e,n.t,n.n,n.sig,n.sl,n.R,n.F,n.g);for(int y:n.gens)printf(" %d",y);puts("");fflush(stdout);}}
   if(z<=s||exp((s-z)/tmp)>(rg()%1000000)/1e6){s=z;m=m2;g=h;cur=n;}}}}
