#include <bits/stdc++.h>
using namespace std;
typedef vector<long long> P; // coefficient vector (use long double? counts fit in ll for n<=30)
P mul(const P&a,const P&b){P c(a.size()+b.size()-1,0);for(size_t i=0;i<a.size();i++)if(a[i])for(size_t j=0;j<b.size();j++)c[i+j]+=a[i]*b[j];return c;}
P add(const P&a,const P&b){P c(max(a.size(),b.size()),0);for(size_t i=0;i<a.size();i++)c[i]+=a[i];for(size_t i=0;i<b.size();i++)c[i]+=b[i];return c;}
P sub(const P&a,const P&b){P c(max(a.size(),b.size()),0);for(size_t i=0;i<a.size();i++)c[i]+=a[i];for(size_t i=0;i<b.size();i++)c[i]-=b[i];return c;}
int n; vector<vector<int>> g;
// returns {in, outDom, outUndom}
array<P,3> dfs(int v,int par){
  P in={0,1}, notin_any={1}, notin_none={1};
  for(int w:g[v]) if(w!=par){ auto c=dfs(w,v);
    in=mul(in, add(add(c[0],c[1]),c[2]));
    notin_any=mul(notin_any, add(c[0],c[1]));
    notin_none=mul(notin_none, c[1]);
  }
  return {in, sub(notin_any,notin_none), notin_none};
}
int main(){
  string s; long long cnt=0, pass=0;
  while(getline(cin,s)){
    // sparse6
    size_t pos=1; n=s[pos++]-63; g.assign(n,{});
    int k=0; while((1<<k)<n)k++; if(n==1)k=0;
    vector<int> bits; for(;pos<s.size();pos++){int c=s[pos]-63; for(int t=5;t>=0;t--)bits.push_back(c>>t&1);}
    size_t i=0; int v=0;
    while(true){
      if(i+1+k>bits.size())break;
      int b=bits[i++]; int x=0; for(int t=0;t<k;t++)x=x*2+bits[i++];
      if(b)v++;
      if(v>=n)break;
      if(x>v) v=x; else {g[x].push_back(v); if(x!=v)g[v].push_back(x);}
    }
    cnt++;
    auto r=dfs(0,-1); P a=add(r[0],r[1]); a.resize(n+1,0);
    int g0=0; while(a[g0]==0)g0++; int m=n-g0; bool ok=true;
    for(int kk=1;kk<m;kk++){long double L=(long double)a[g0+kk]*a[g0+kk],R=(long double)a[g0+kk-1]*a[g0+kk+1]*(1+1.0L/kk)*(1+1.0L/(m-kk)); if(L<R*(1-1e-15L)){ok=false;break;}}
    if(!ok)continue; pass++;
    bool sun=true; if(n>2){vector<int> lc(n,0); vector<bool> lf(n,false);
      for(int u=0;u<n;u++) if(g[u].size()==1){lf[u]=true; lc[g[u][0]]++;}
      for(int u=0;u<n;u++) if(!lf[u]&&(lc[u]<1||lc[u]>2)) sun=false;}
    if(!sun){printf("%s",s.c_str()); for(int kk=g0;kk<=n;kk++)printf(" %lld",a[kk]); printf("\n");}
  }
  fprintf(stderr,"trees %lld newton %lld\n",cnt,pass);
}
