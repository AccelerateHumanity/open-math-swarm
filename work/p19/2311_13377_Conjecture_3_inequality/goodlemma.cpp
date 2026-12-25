// Key Lemma test: T strong of order n>=4 with diam(T)<=D, D>=3. g(T,D) = #{w : T-w strong and diam(T-w)<=D}.
// Claim: g(T,D) >= n-D+1. Reads gentourng ascii. For each T, checks all D from max(diam,3) to n-1.
#include <bits/stdc++.h>
using namespace std; typedef unsigned U; typedef long long ll;
int n;U o[20];
int diam(U R){int d=0;for(U t=R;t;t&=t-1){int s=__builtin_ctz(t);U S=1u<<s,f=S;int k=0;while(S!=R){U g=0;for(U q=f;q;q&=q-1)g|=o[__builtin_ctz(q)];f=g&~S&R;if(!f)return 99;k++;S|=f;}d=max(d,k);}return d;}
int main(int argc,char**argv){n=atoi(argv[1]);U F=(1u<<n)-1;string line;ll tot=0,bad=0;map<pair<int,int>,int> mins;
 while(getline(cin,line)){if(line.size()<(size_t)n*(n-1)/2)continue;memset(o,0,sizeof o);int p=0;
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){if(line[p++]=='1')o[i]|=1u<<j;else o[j]|=1u<<i;}
  int d=diam(F);tot++;int dw[20];for(int w=0;w<n;w++)dw[w]=diam(F&~(1u<<w));
  for(int D=max(d,3);D<n;D++){int g=0;for(int w=0;w<n;w++)if(dw[w]<=D)g++;auto key=make_pair(d,D);if(!mins.count(key)||g<mins[key])mins[key]=g;
   if(g<n-D+1){bad++;if(bad<6)printf("FAIL d=%d D=%d g=%d %s\n",d,D,g,line.c_str());}}}
 printf("n=%d T=%lld fails=%lld\n",n,tot,bad);for(auto&q:mins)printf(" d=%d D=%d min g=%d (need %d)\n",q.first.first,q.first.second,q.second,n-q.first.second+1);}
