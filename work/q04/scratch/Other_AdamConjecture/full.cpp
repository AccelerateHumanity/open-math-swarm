// independent check: all N(s,e) of T(QR7,4,m) by subset DP
#include <bits/stdc++.h>
using namespace std;typedef unsigned long long ll;typedef unsigned u32;
int main(int c,char**v){int m=atoi(v[1]),d=7,k=4,n=1+d+m;vector<u32>T(n,0),In(n,0);int S[3]={1,2,4};
 auto arc=[&](int a,int b){T[a]|=1u<<b;In[b]|=1u<<a;};
 for(int o=0;o<d;o++){arc(0,1+o);for(int s:S)arc(1+o,1+(o+s)%d);for(int i=0;i<m;i++)if(i<k)arc(1+o,8+i);else arc(8+i,1+o);}
 for(int i=0;i<m;i++){arc(8+i,0);for(int j=i+1;j<m;j++)arc(8+i,8+j);}
 for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)assert(((T[a]>>b&1)^(T[b]>>a&1))==1);
 printf("out-masks:");for(u32 x:T)printf(" %u",x);puts("");
 vector<vector<ll>>N(n,vector<ll>(n));vector<ll>D((size_t)n<<n);
 for(int s=0;s<n;s++){fill(D.begin(),D.end(),0);D[((size_t)1<<s)*n+s]=1;for(size_t M=1;M<(1ull<<n);M++)if(M>>s&1)for(u32 a=M;a;a&=a-1){int x=__builtin_ctz(a);ll q=D[M*n+x];if(!q)continue;N[s][x]+=q;for(u32 b=T[x]&~(u32)M;b;b&=b-1){int y=__builtin_ctz(b);D[(M|1u<<y)*n+y]+=q;}}}
 auto nm=[&](int x){return x==0?string("u"):x<=7?"o"+to_string(x-1):"i"+to_string(x-7);};
 for(int o=1;o<=7;o++)printf("N(u,o)=%llu N(o,u)=%llu\n",N[0][o],N[o][0]);
 printf("arcs a->b with N(b,a)>=N(a,b):");int g=0;for(int a=0;a<n;a++)for(int b=0;b<n;b++)if(T[a]>>b&1&&N[b][a]>=N[a][b]){g++;printf(" %s>%s(%.3f)",nm(a).c_str(),nm(b).c_str(),(double)N[b][a]/N[a][b]);}
 printf("\ngood %d of %d\n",g,n*(n-1)/2);
 printf("outdeg:");for(auto x:T)printf(" %d",__builtin_popcount(x));puts("");}
