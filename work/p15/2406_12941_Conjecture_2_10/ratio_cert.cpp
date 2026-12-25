// For street length n and meter c (1<=c<=n-1), states w = ordered windows of c distinct spots.
// Phi_0=1, Phi_{k+1}(w)=sum over free x of g_w(x) Phi_k(w_2..w_c,x).   lo_k=min Phi_{k+1}/Phi_k, hi_k=max.
// For m>=k+c:  lo_k(c) <= mpf_{m+1}(c)/mpf_m(c) <= hi_k(c).
// Certificate for t->t+1, all m: hi_k'(t+1) <= lo_k(t) for some k,k', and mpf_m(t+1)<=mpf_m(t) for m<=max(k'+t+1,k+t).
// All arithmetic is sums/products of nonnegative doubles, relative error < 1e-12 here; comparisons use margin 1e-10
// (except equalities m<=t+1, where both sides are |PF_{m,n}|).
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
using namespace std; typedef double D; typedef long long ll;
struct Res{vector<D> lo,hi,mp;};
Res run(int n,int c,int K){
  vector<ll> rad(c+1);ll S=1;for(int i=0;i<c;i++)S*=n-i; // digit i in [0,n-i), index = mixed radix, digit c-1 fastest
  vector<ll> mul(c);ll q=1;for(int i=c-1;i>=0;i--){mul[i]=q;q*=n-i;}
  vector<D> v(S,1.0),u(S),W(K? S:0);
  Res R;R.mp.push_back(1);for(int m=1;m<=c;m++){D p=n-m+1;for(int j=1;j<m;j++)p*=n+1;R.mp.push_back(p);}
  for(int k=0;k<=K;k++){
    D lo=1e300,hi=0,tot=0;
    #pragma omp parallel for reduction(min:lo) reduction(max:hi) reduction(+:tot) schedule(static)
    for(ll id=0;id<S;id++){
      int x[16];ll r=id;unsigned occ=0,used=0;int dig[16];
      for(int i=0;i<c;i++){dig[i]=r/mul[i];r%=mul[i];}
      D wt=1;
      static thread_local bool big[256];
      if(n<=30){
        for(int i=0;i<c;i++){unsigned fr=~used&((1u<<n)-1);for(int d=dig[i];d;d--)fr&=fr-1;int p=__builtin_ctz(fr);x[i]=p;
          int g=1;for(int y=p-1;y>=0&&(used>>y&1);y--)g++;wt*=g;used|=1u<<p;}
      }else{
        for(int i=0;i<c;i++){int d=dig[i];int p=-1;for(;;){p++;bool o=false;for(int j=0;j<i;j++)if(x[j]==p)o=true;if(!o){if(!d)break;d--;}}
          x[i]=p;int g=1;for(int y=p-1;;y--){bool o=false;for(int j=0;j<i;j++)if(x[j]==y)o=true;if(!o)break;g++;}wt*=g;}
      }
      (void)occ;(void)big;
      // new window (x[1..c-1], new): base index
      ll base=0;for(int i=1;i<c;i++){int d=dig[i]+(x[0]<x[i]);base+=d*mul[i-1];}
      // correct digits: digit of x_i among spots not in {x_1..x_{i-1}} (x_0 released): dig[i]+[x0<x_i]
      D s=0;int g=0,cnt=0; int y[16];for(int i=0;i<c;i++)y[i]=x[i];sort(y,y+c);int py=0;
      for(int p=0;p<n;p++){g++;
        if(py<c&&y[py]==p){py++; if(p==x[0])cnt++; continue;}
        // digit of p among spots not in x_1..x_{c-1}: cnt = number of such spots <p
        s+=g*v[base+cnt];cnt++;g=0;}
      u[id]=s;tot+=wt*v[id];D ra=s/v[id];if(ra<lo)lo=ra;if(ra>hi)hi=ra;
    }
    R.lo.push_back(lo);R.hi.push_back(hi);
    if(k)R.mp.push_back(tot); // mpf_{c+k}
    swap(u,v);
  }
  return R;
}
int main(int ac,char**av){int n1=atoi(av[1]),n2=atoi(av[2]),t1=atoi(av[3]),t2=atoi(av[4]),K=atoi(av[5]);
 for(int n=n1;n<=n2;n++){Res P;bool have=false;
  for(int t=t1;t<=min(t2,n-2);t++){
   if(!have)P=run(n,t,K);Res Q=run(n,t+1,K);have=true;
   int bk=-1;for(int k=0;k<=K&&bk<0;k++)if(Q.hi[k]*(1+1e-10)<=P.lo[k])bk=k;
   bool ok=bk>=0;int M=bk+t+1;D worst=0;
   if(ok)for(int m=t+2;m<=M+1&&m<(int)Q.mp.size()&&m<(int)P.mp.size();m++){D r=Q.mp[m]/P.mp[m];worst=max(worst,r);if(!(r<=1-1e-10))ok=false;}
   if(ok&&(M>=(int)Q.mp.size()||M>=(int)P.mp.size()))ok=false;
   printf("n=%d t=%d->%d: %s k=%d  hi(t+1)=%.9f <= lo(t)=%.9f  max small-m ratio %.6f\n",n,t,t+1,ok?"OK all m":"FAIL",bk,Q.hi[max(bk,0)],P.lo[max(bk,0)],worst);fflush(stdout);
   if(!ok){printf("   last: hi=%.9f lo=%.9f\n",Q.hi[K],P.lo[K]);}
   P=Q;}
 }}
