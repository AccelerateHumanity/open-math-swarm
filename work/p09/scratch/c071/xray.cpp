// enumerate S^2(lambda) for shape {b^a, c^1} (or {1^a,2^b,3}) and look for permutations with that xray
// usage: xray m1 a1 m2 a2 [m3 a3] seed samples(0=all)  : a1 parts of size m1 ...
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
int n; mt19937_64 rng(1);
int need[128]; bool rowu[64],colu[64]; ll nodes,lim;
int dfs(int left){ if(!left)return 1; if(++nodes>lim)return -1;
 int best=1e9,type=0,id=0;
 // rows, cols, sums
 for(int i=0;i<n;i++)if(!rowu[i]){int c=0;for(int j=0;j<n;j++)if(!colu[j]&&need[i+j])c++;if(c<best){best=c;type=0;id=i;}if(!c)return 0;}
 for(int j=0;j<n;j++)if(!colu[j]){int c=0;for(int i=0;i<n;i++)if(!rowu[i]&&need[i+j])c++;if(c<best){best=c;type=1;id=j;}if(!c)return 0;}
 for(int s=0;s<2*n-1;s++)if(need[s]){int c=0;for(int i=max(0,s-n+1);i<=min(s,n-1);i++)if(!rowu[i]&&!colu[s-i])c++;if(c<need[s])return 0;if(c-need[s]+1<best){best=c-need[s]+1;type=2;id=s;}}
 vector<int> o;
 if(type==0){for(int j=0;j<n;j++)if(!colu[j]&&need[id+j])o.push_back(j);}
 else if(type==1){for(int i=0;i<n;i++)if(!rowu[i]&&need[id+i])o.push_back(i);}
 else for(int i=max(0,id-n+1);i<=min(id,n-1);i++)if(!rowu[i]&&!colu[id-i])o.push_back(i);
 shuffle(o.begin(),o.end(),rng);
 if(type<2){for(int x:o){int i=type==0?id:x,j=type==0?x:id;rowu[i]=colu[j]=1;need[i+j]--;int r=dfs(left-1);rowu[i]=colu[j]=0;need[i+j]++;if(r)return r;}return 0;}
 // sum: branch on cell in / out ; do: first cell in, else exclude it for this sum -> emulate by choosing which is the smallest-index chosen cell
 int q=need[id];need[id]=0;
 function<int(int,int)> rec=[&](int k,int c)->int{ if(!c)return dfs(left-q); for(int x=k;x+c<=(int)o.size();x++){int i=o[x],j=id-i;rowu[i]=colu[j]=1;int r=rec(x+1,c-1);rowu[i]=colu[j]=0;if(r)return r;}return 0;};
 int r=rec(0,q);need[id]=q;return r;}
ll total=0,bad=0,unk=0,seen=0;double pr=1;
void test(const vector<pair<int,int>>&s){ // (value,mult)
 total++; // reversal symmetry
 vector<pair<int,int>> r;for(int i=s.size()-1;i>=0;i--)r.push_back({2*n-2-s[i].first,s[i].second}); if(r<s)return;
 if(pr<1&&(rng()>>11)*0x1p-53>pr)return; seen++;
 memset(need,0,sizeof need);for(auto&p:s)need[p.first]=p.second;
 int res=-1;for(ll L=2000;L<=200000000&&res<0;L*=4){nodes=0;lim=L;res=dfs(n);if(L>5e6)break;}
 if(res<=0){(res?unk:bad)++;printf(res?"UNKNOWN":"BAD");for(auto&p:s)printf(" %d:%d",p.first,p.second);puts("");fflush(stdout);}
}
int m[3],a[3],K; vector<pair<int,int>> cur;
void gen(int t,int sum,int last){ // t entries used
 if(t==n){if(sum==n*(n-1))test(cur);return;}
 for(int k=0;k<K;k++)if(a[k]){a[k]--;int M=m[k];
  int R=n-t-M; // remaining entries after this, each > v
  for(int v=last+1;v<=2*n-2;v++){ // Landau at each partial
   int s2=sum+M*v; bool ok=1;for(int q=1;q<=M;q++)if(sum+q*v<(t+q)*(t+q-1)){ok=0;break;}
   if(!ok)continue; int tt=t+M;
   if(s2+R*(v+1)>n*(n-1))break; if(R==0&&s2!=n*(n-1))continue;
   cur.push_back({v,M});gen(tt,s2,v);cur.pop_back();}
  a[k]++;}
}
int main(int c,char**v){K=0;int i=1;int groups=atoi(v[i++]);for(int g=0;g<groups;g++){m[K]=atoi(v[i++]);a[K]=atoi(v[i++]);n+=m[K]*a[K];K++;}
 pr=atof(v[i]);gen(0,0,-1);printf("n=%d |S2|=%lld tested %lld bad %lld unknown %lld\n",n,total,seen,bad,unk);}
