// c1(lam/mu) = [t^1] Omega(Q_{lam/mu};t) = (log zeta)(mu,lam) exactly, for ALL strict mu<=lam with lam_1<=n.
// strict partition = bitmask (bit p-1 <-> part p). Residues mod three primes ~2^61, L=lcm(1..n(n+1)/2); L*c1 recovered by CRT.
#include <bits/stdc++.h>
#include <thread>
#include <mutex>
#include <atomic>
using namespace std; typedef uint64_t u; typedef unsigned __int128 U; typedef __int128 I;
const u P[3]={2305843009213693951ULL,2305843009213693921ULL,2305843009213693907ULL};
u pw(u a,u e,u p){u r=1;for(;e;e>>=1,a=(U)a*a%p)if(e&1)r=(U)r*a%p;return r;}
int n; 
string str(int m){string s="(";for(int p=n;p;p--)if(m>>(p-1)&1)s+=to_string(p)+",";return s+")";}
int main(int c,char**v){ n=atoi(v[1]); int T=atoi(v[2]); int N=1<<n,h=n*(n+1)/2; const int B=32;
 vector<vector<int>> part(N); vector<int> sz(N);
 for(int m=0;m<N;m++)for(int p=n;p;p--)if(m>>(p-1)&1){part[m].push_back(p);sz[m]+=p;}
 // cells (i,j) i=row 0.., j=0..n-1-i in row; linear extension by rows; upset of (i,j): in row i+d all shifted columns >= i+j => row position >= j-d
 struct Op{int x,y;}; vector<vector<Op>> ops;
 for(int i=n-1;i>=0;i--)for(int j=n-1-i;j>=0;j--){ vector<Op> o;
  for(int x=0;x<N;x++) if((int)part[x].size()>i&&part[x][i]>j){int y=0;for(int r=0;r<(int)part[x].size();r++){int q=part[x][r];if(r>=i)q=min(q,max(0,j-(r-i)));if(q)y|=1<<(q-1);}
   o.push_back({x,y});} ops.push_back(o);}
 u Lr[3]={1,1,1}; long double Lc=1; for(int k=2;k<=h;k++){int a=k,p=2;while(a%p)p++;while(a%p==0)a/=p;if(a==1){Lc*=p;for(int q=0;q<3;q++)Lr[q]=(U)Lr[q]*p%P[q];}}
 if(Lc>powl(2,181)){puts("L too large");return 1;}
 vector<u> co[3]; for(int q=0;q<3;q++){co[q].resize(h+1);for(int k=1;k<=h;k++){u a=(U)Lr[q]*pw(k,P[q]-2,P[q])%P[q];co[q][k]=k%2?a:(P[q]-a)%P[q];}}
 u inv=pw(P[0]%P[1],P[1]-2,P[1]); u inv01_2=pw((U)P[0]*P[1]%P[2],P[2]-2,P[2]);
 atomic<int> nx(0); mutex mu; long pos=0,neg=0,zero=0,zconn=0; double mn=1e9; string mns;
 auto work=[&]{ vector<u> f(N*B),g(N*B); vector<u> R[3]; for(;;){int b=nx.fetch_add(B); if(b>=N)break;
  for(int q=0;q<3;q++){u p=P[q];R[q].assign(N*B,0);fill(f.begin(),f.end(),0);for(int s=0;s<B;s++)f[(b+s)*B+s]=1;
   for(int k=1;k<=h;k++){g=f; for(auto&o:ops)for(auto&e:o){u*__restrict X=&g[e.x*B];const u*__restrict Y=&g[e.y*B];for(int s=0;s<B;s++){u t=X[s]+Y[s];X[s]=min(t,t-p);}}
    bool any=false; u cc=co[q][k]; for(size_t z=0;z<g.size();z++){u t=g[z]>=f[z]?g[z]-f[z]:g[z]+p-f[z];f[z]=t;if(t){any=true;R[q][z]=((U)t*cc+R[q][z])%p;}}
    if(!any)break;}}
  long po=0,ne=0,ze=0,zc=0;double m2=1e9;string ms;
  for(int x=0;x<N;x++)for(int s=0;s<B;s++){int m=b+s; auto&a=part[x],&d=part[m]; if(x==m||d.size()>a.size())continue;bool ok=1;for(size_t i=0;i<d.size();i++)ok&=d[i]<=a[i];if(!ok)continue;
   u r0=R[0][x*B+s],r1=R[1][x*B+s]; u dd=(r1+P[1]-r0%P[1])%P[1]; u d1=(U)dd*inv%P[1]; U lo=(U)r0+(U)P[0]*d1; u r2=R[2][x*B+s]; u d2=(U)((r2+P[2]-(u)(lo%P[2]))%P[2])*inv01_2%P[2];
   // value = lo + P0*P1*d2 in [0,P0P1P2), mixed radix digits (r0,d1,d2); symmetric residue
   U M2=(U)P[0]*P[1]; bool isneg=d2>P[2]/2; long double val= isneg? -((long double)M2*(P[2]-d2)-(long double)lo) : (long double)M2*d2+(long double)lo; if(!isneg&&d2==0&&lo==0)val=0;
   if((isneg?P[2]-d2:d2)>P[2]/4+0ULL+ (P[2]/5)) {lock_guard<mutex> l(mu);puts("RANGE WARNING");}
   if(val>0)po++; else if(val<0){ne++;lock_guard<mutex> l(mu);printf("NEG %s/%s %g\n",str(x).c_str(),str(m).c_str(),(double)(val/Lc));}
   else {ze++; bool conn=d.size()<a.size(); size_t i0=0; while(i0<a.size()&&i0<d.size()&&a[i0]==d[i0])i0++; size_t e=a.size(); while(e>0&&e<=d.size()&&a[e-1]==d[e-1])e--; 
     conn=true;for(size_t i=i0;i+1<e;i++){int st=i<d.size()?d[i]:0; if(st>=a[i+1]+1)conn=false; if(st>=a[i])conn=false;} if(conn){zc++;}}
   if(val!=0){double w=(double)(val/Lc)*(sz[x]-sz[m]);if(w<m2){m2=w;ms=str(x)+"/"+str(m);}}}
  lock_guard<mutex> l(mu);pos+=po;neg+=ne;zero+=ze;zconn+=zc;if(m2<mn){mn=m2;mns=ms;}}};
 vector<thread> t;for(int i=0;i<T;i++)t.emplace_back(work);for(auto&x:t)x.join();
 printf("n=%d pos=%ld neg=%ld zero=%ld (connected zero=%ld) min cells*c1=%g at %s\n",n,pos,neg,zero,zconn,mn,mns.c_str());
}
