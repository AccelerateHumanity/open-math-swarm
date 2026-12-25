#include <bits/stdc++.h>
using namespace std; int m; int p[16]; long long tot=0,ba=0,bb=0;
int vc(vector<unsigned> adj,int k){ int b=-1,d=0; for(int i=0;i<m;i++){int c=__builtin_popcount(adj[i]); if(c>d)d=c,b=i;} if(d==0)return 1; if(k==0)return 0; int e=0;for(auto x:adj)e+=__builtin_popcount(x); if(e/2>k*d)return 0;
 auto a=adj; for(int i=0;i<m;i++)a[i]&=~(1u<<b); a[b]=0; if(vc(a,k-1))return 1; unsigned N=adj[b]; int q=__builtin_popcount(N); if(q>k||d<=1)return 0; a=adj; for(int i=0;i<m;i++){a[i]&=~N; if(N>>i&1)a[i]=0;} return vc(a,k-q);}
void chk(){ vector<unsigned> a(m,0); int E=0; for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)if(p[i]>p[j]){a[i]|=1u<<j;a[j]|=1u<<i;E++;}
 int mx=0; for(int r=0;r<m-1;r++){mx=max(mx,p[r]); if(mx==r)return;} tot++; int g=E-m+1; bool ok=false;
 for(int i=0;i<m&&!ok;i++)for(int j=i;j<m&&!ok;j++)for(int k=j;k<m&&!ok;k++){unsigned S=1u<<i|1u<<j|1u<<k;int e=0;for(int v=0;v<m;v++)if(!(S>>v&1))e+=__builtin_popcount(a[v]&~S); if(e/2<=g)ok=true;}
 if(!ok){if(ba++<3){printf("BAD a g=%d:",g);for(int i=0;i<m;i++)printf(" %d",p[i]+1);puts("");}}
 if(g+2<m-1&&!vc(a,g+2)){if(bb++<3){printf("BAD b g=%d:",g);for(int i=0;i<m;i++)printf(" %d",p[i]+1);puts("");}}}
void rec(int r,int used){ if(r==m){chk();return;} for(int v=0;v<m;v++)if(!(used>>v&1)){ bool ok=true; for(int k=0;k<r&&ok;k++)if(p[k]<v)for(int j=0;j<k&&ok;j++)if(p[j]>p[k]&&p[j]<v)for(int i=0;i<j;i++)if(p[i]<p[k]){ok=false;break;} // p_i<p_k<p_j<v
 if(ok){p[r]=v;rec(r+1,used|1<<v);}}}
int main(int c,char**v){for(m=4;m<=atoi(v[1]);m++){tot=ba=bb=0;rec(0,0);printf("m=%d tot=%lld bad_a=%lld bad_b=%lld\n",m,tot,ba,bb);fflush(stdout);}}
