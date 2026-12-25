// Counts preimages of SC_{1 23} (2,3 adjacent). mode "all": every tau in S_n; mode "top": tau with tau_1=n.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
#include <cstdint>
#include <cstring>
using namespace std;
typedef unsigned long long u64;
static bool contains(const int*st,int h){ // st[0]=bottom, st[h-1]=top; read from top to bottom
  for(int j=0;j+1<h;j++) if(st[j+1]<st[j]) for(int i=j+2;i<h;i++) if(st[i]<st[j+1]) return true;
  return false;}
static void sc(const int*t,int n,int*o){int st[32],h=0,k=0;
  for(int a=0;a<n;a++){ for(;;){st[h]=t[a]; if(!contains(st,h+1))break; o[k++]=st[--h];} h++; }
  while(h)o[k++]=st[--h];}
static u64 rk(const int*p,int n){u64 r=0;unsigned m=0;for(int i=0;i<n;i++){m|=1u<<p[i];r=r*(n-i)+(p[i]-__builtin_popcount(m&((1u<<p[i])-1)));}return r;}
static void unrk(u64 r,int n,int*p){int c[32];for(int i=n-1;i>=0;i--){c[i]=r%(n-i);r/=(n-i);}vector<int>v;for(int i=0;i<n;i++)v.push_back(i);for(int i=0;i<n;i++){p[i]=v[c[i]];v.erase(v.begin()+c[i]);}}
int main(int c,char**v){int n=atoi(v[1]);bool top=c>2&&!strcmp(v[2],"top");int m=top?n-1:n;u64 f=1;for(int i=2;i<=m;i++)f*=i;
 vector<uint16_t>cnt(f);int t[32],o[32];for(int i=0;i<m;i++)t[top+i]=i;if(top)t[0]=n-1;
 do{sc(t,n,o);cnt[rk(o,m)]++;}while(next_permutation(t+top,t+n));
 vector<u64>H(65536);for(auto x:cnt)H[x]++;int s=0;for(int x=65535;x>0&&s<6;x--)if(H[x]){printf("n=%d value %d: %llu perms",n,x,H[x]);s++;
  if(H[x]<=8)for(u64 r=0;r<f;r++)if(cnt[r]==x){unrk(r,m,o);if(top)o[m]=n-1;printf(" |");for(int i=0;i<n;i++)printf(" %d",o[i]+1);}puts("");}
}
