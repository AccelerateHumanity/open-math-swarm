// rows of A371822 by brute force; exact Lehmer codes for n<=20, 64-bit mixing beyond
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u;
static vector<u> tab; static vector<unsigned> stamp; static unsigned cur=0; static u M;
static int n; static int a[64]; static long cnt[64]; static bool big;
static inline u mix(u x){x^=x>>32;x*=0xd6e8feb86659fd93ULL;x^=x>>32;return x;}
static inline void ins(u c,int k){u h=mix(c*64+k)&M; u key=c;
 // tables per level avoided: key combined with k
 key=big? c : c; while(stamp[h]==cur){ if(tab[h]==key) return; h=(h+1)&M;} stamp[h]=cur;tab[h]=key;cnt[k]++;}
// exact code: sum over lengths of offset: code_k in [0,k!), offset by sum_{j<k} j!  (fits in 64 bits for k<=20)
static u off[64];
static void dfs(int i,u mask,u code,int k){ if(i==n){ins(big?code*0x9E3779B97F4A7C15ULL+k:code+off[k],k);return;}
 dfs(i+1,mask,code,k);
 int r=__builtin_popcountll(mask&((1ULL<<a[i])-1));
 u nc= big? mix(code+0x9E3779B97F4A7C15ULL*(r+1)+((u)k<<40)) : code*(k+1)+r;
 dfs(i+1,mask|(1ULL<<a[i]),nc,k+1);}
static long density(const vector<int>&s){ n=s.size(); for(int i=0;i<n;i++)a[i]=s[i]; big=n>20; memset(cnt,0,sizeof cnt); cur++; dfs(0,0,0,0); long t=0; for(int k=0;k<=n;k++)t+=cnt[k]; return t;}
int breadth(const vector<int>&s){int b=99;for(size_t i=0;i<s.size();i++)for(size_t j=i+1;j<s.size();j++)b=min(b,(int)(j-i)+abs(s[i]-s[j]));return b;}
int main(int c,char**v){int N=atoi(v[1]); off[0]=0;u f=1;off[1]=1;for(int k=2;k<=20;k++){f*=k-1;off[k]=off[k-1]+f;}
 vector<int> p={3,1,2};
 for(int m=4;m<=N;m++){ M=(1ULL<<(m+1))-1; tab.assign(M+1,0);stamp.assign(M+1,0);cur=0;
  set<vector<int>> C; for(int i=0;i<m;i++){auto q=p;q.insert(q.begin()+i,m);for(int r=0;r<m;r++){auto t=q;rotate(t.begin(),t.begin()+r,t.end());C.insert(t);}}
  long best=-1;vector<int>b; vector<long>bc; map<int,long> bb; for(auto&s:C){long d=density(s);int br=breadth(s);bb[br]=max(bb[br],d); if(d>best){best=d;b=s;bc.assign(cnt,cnt+m+1);}}
  p=b; printf("n=%d breadth=%d T(n,n-2)=%ld C=%d density=%ld row:",m,breadth(p),bc[m-2],m*(m-1)/2,best);for(int x:p)printf(" %d",x);printf("\n   T:");for(int k=1;k<=m;k++)printf(" %ld",bc[k]);printf("\n   best density by breadth:");for(auto&x:bb)printf(" %d:%ld",x.first,x.second);puts("");fflush(stdout);}
}
