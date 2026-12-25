// does every indecomposable 1324-avoider of length m have a CONNECTED dominating set of size <=3 in its inversion graph? (implies part (a))
#include <bits/stdc++.h>
using namespace std; int m,p[16]; long long tot,bad;
void chk(){unsigned a[16]={0};int mx=0;for(int r=0;r<m-1;r++){mx=max(mx,p[r]);if(mx==r)return;}
 for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)if(p[i]>p[j]){a[i]|=1u<<j;a[j]|=1u<<i;} tot++;unsigned full=(1u<<m)-1;
 for(int i=0;i<m;i++)for(int j=0;j<m;j++)if(a[i]>>j&1)for(int k=0;k<m;k++)if(k!=j&&(a[i]>>k&1))if(((a[i]|a[j]|a[k]|1u<<i|1u<<j|1u<<k)&full)==full)return;
 if(bad++<3){for(int i=0;i<m;i++)printf(" %d",p[i]+1);puts("");}}
void rec(int r,int u){if(r==m){chk();return;}for(int v=0;v<m;v++)if(!(u>>v&1)){bool ok=true;for(int k=0;k<r&&ok;k++)if(p[k]<v)for(int j=0;j<k&&ok;j++)if(p[j]>p[k]&&p[j]<v)for(int i=0;i<j;i++)if(p[i]<p[k]){ok=false;break;}if(ok){p[r]=v;rec(r+1,u|1<<v);}}}
int main(){for(m=4;m<=11;m++){tot=bad=0;rec(0,0);printf("m=%d tot=%lld no connected dominating triple=%lld\n",m,tot,bad);}}
