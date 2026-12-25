// Independent recheck (review, part PROOF). Reads graph6 from stdin (nauty-geng -q n); argument: n.
// b1 = dim ker d1 - rank d2 with signed boundary matrices, over F_2, F_3 and F_1000003.
// For every m: maximum, number of maximisers, number whose complement is connected.
// Also checks, for every complement-disconnected graph and every admissible bipartition,
// b1 = (c_A-1)(c_B-1) and the inequality 2px-x(x+1)+2qy-y(y+1) <= 2*(missing edges).
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
static ll pw(ll a,ll e,ll p){ll r=1;for(a%=p;e;e>>=1,a=a*a%p)if(e&1)r=r*a%p;return r;}
int rk(vector<vector<ll>> M,ll p){ if(M.empty())return 0; int r=0,R=M.size(),C=M[0].size();
  for(auto&v:M)for(auto&x:v)x=((x%p)+p)%p;
  for(int c=0;c<C&&r<R;c++){int i=r;while(i<R&&!M[i][c])i++; if(i==R)continue; swap(M[i],M[r]);
    ll iv=pw(M[r][c],p-2,p); for(i=r+1;i<R;i++)if(M[i][c]){ll f=M[i][c]*iv%p;for(int j=c;j<C;j++)M[i][j]=((M[i][j]-f*M[r][j])%p+p)%p;} r++;}
  return r;}
int n; typedef array<array<bool,16>,16> G;
int b1(const G&g,ll p){ vector<vector<int>> id(n,vector<int>(n,-1)); int m=0;
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(g[i][j])id[i][j]=m++;
  vector<vector<ll>> d1,d2;
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(g[i][j]){vector<ll>v(n);v[j]=1;v[i]=-1;d1.push_back(v);}
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++)if(g[i][j]&&g[j][k]&&g[i][k]){
    vector<ll>v(m);v[id[j][k]]=1;v[id[i][k]]=-1;v[id[i][j]]=1;d2.push_back(v);}
  return m-rk(d1,p)-rk(d2,p);}
int comps(const G&g,int S,bool co){int c=0;while(S){c++;int st=S&-S;S^=st;while(st){int u=__builtin_ctz(st);st&=st-1;
   for(int v=0;v<n;v++)if(S>>v&1&&(g[u][v]!=co)){S^=1<<v;st|=1<<v;}}}return c;}
int main(int c,char**a){ n=atoi(a[1]); const ll P[3]={2,3,1000003};
  map<int,array<int,3>> best[3]; map<int,string> ex; long tot=0,split=0,bad=0,part=0; string s;
  while(getline(cin,s)){ tot++; G g{}; int t=0,m=0; for(int j=1;j<n;j++)for(int i=0;i<j;i++,t++)
      if((s[1+t/6]-63)>>(5-t%6)&1)g[i][j]=g[j][i]=1,m++;
    int full=(1<<n)-1; bool con=comps(g,full,true)==1; int b[3]; 
    for(int q=0;q<3;q++){b[q]=b1(g,P[q]); auto it=best[q].find(m);
      if(it==best[q].end())it=best[q].emplace(m,array<int,3>{-1,0,0}).first; auto&x=it->second;
      if(b[q]>x[0]){x={b[q],0,0};if(!q)ex.erase(m);} if(b[q]==x[0]){x[1]++;if(con){x[2]++;if(!q)ex[m]=s;}}}
    if(!con){split++; for(int S=1;S<full;S+=2){bool ok=1;for(int i=0;i<n&&ok;i++)if(S>>i&1)for(int j=0;j<n;j++)if(!(S>>j&1)&&!g[i][j]){ok=0;break;}
       if(!ok)continue; part++; int x=comps(g,S,false)-1,y=comps(g,full^S,false)-1,p=__builtin_popcount(S),q=n-p;
       if(b[0]!=x*y||b[1]!=x*y||b[2]!=x*y||2*p*x-x*(x+1)+2*q*y-y*(y+1)>2*(n*(n-1)/2-m))bad++;}}
  }
  printf("n=%d graphs=%ld split=%ld bipartitions=%ld violations=%ld fields_agree=%d\n",n,tot,split,part,bad,best[0]==best[1]&&best[1]==best[2]);
  for(auto&[m,x]:best[0])if(x[2])printf("  m=%d%s max=%d maximisers=%d nonsplit=%d e.g. %s\n",m,m>=n*n/4?" (>=n^2/4)":"",x[0],x[1],x[2],ex[m].c_str());
}
