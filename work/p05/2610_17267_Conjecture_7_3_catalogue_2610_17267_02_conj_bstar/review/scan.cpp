// Heuristic scan (not a proof): g(a,b) taken as largest nonrep n <= 40ab, for 3<=a,b<=LIM coprime.
// Reports max ratio g(a,c(a,b))/g(a,b) separately for a<b and a>b.
#include <cstdio>
#include <cstdlib>
#include <numeric>
typedef long long ll;
bool rep(ll n,ll a,ll b){ for(ll x=0;a*x<=n;x++){ ll r=n-a*x; if(r%b==0 && std::gcd(x,r/b)==1) return true;} return false;}
ll g(ll a,ll b){ for(ll n=40*a*b;n>=0;n--) if(!rep(n,a,b)) return n; return -1;}
int main(int argc,char**argv){ int L=atoi(argv[1]); double best[2]={0,0}; int ba[2],bb[2];
 for(ll a=3;a<=L;a++) for(ll b=3;b<=L;b++){ if(a==b||std::gcd(a,b)!=1) continue; ll c=b+1; while(std::gcd(c,a)!=1) c++;
  double r=(double)g(a,c)/g(a,b); int k=a>b; if(r>best[k]){best[k]=r;ba[k]=a;bb[k]=b;} }
 printf("a<b max ratio %.4f at (%d,%d)\na>b max ratio %.4f at (%d,%d)\n",best[0],ba[0],bb[0],best[1],ba[1],bb[1]);}
