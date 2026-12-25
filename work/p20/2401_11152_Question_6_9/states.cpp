// Value iteration on boundary states.  A state is a multiset of open facets (4-multisets of vertex labels, up to renaming)
// of a connected partially glued complex; value = 4*(#vertices) - 3*(#simplices), maximised. Only states with <= S open facets.
#include <bits/stdc++.h>
using namespace std; typedef array<unsigned char,4> F; typedef vector<F> B;
static B relabel(const B&b,const vector<int>&p){B r=b;for(auto&f:r){for(auto&x:f)x=p[x];sort(f.begin(),f.end());}sort(r.begin(),r.end());return r;}
static B best;static bool have;
static void refine(const B&b,vector<int>&col,int n){
  while(1){vector<vector<long long>> sig(n);
    for(int v=0;v<n;v++)sig[v].push_back(col[v]);
    for(auto&f:b){array<int,4>c;for(int i=0;i<4;i++)c[i]=col[f[i]];auto d=c;sort(d.begin(),d.end());long long h=0;for(int x:d)h=h*32+x;
      for(int i=0;i<4;i++)if(i==0||f[i]!=f[i-1]){int m=0;for(int j=0;j<4;j++)m+=f[j]==f[i];sig[f[i]].push_back(h*8+m);}}
    for(auto&s:sig)sort(s.begin()+1,s.end());
    auto u=sig;sort(u.begin(),u.end());u.erase(unique(u.begin(),u.end()),u.end());
    set<int> old(col.begin(),col.end());
    for(int v=0;v<n;v++)col[v]=lower_bound(u.begin(),u.end(),sig[v])-u.begin();
    if(u.size()==old.size())return;}}
static void rec(const B&b,vector<int> col,int n){refine(b,col,n);vector<int>cnt(n+1,0);for(int c:col)cnt[c]++;int t=-1;for(int c=0;c<n;c++)if(cnt[c]>1){t=c;break;}
  if(t<0){B r=relabel(b,col);if(!have||r<best){best=r;have=true;}return;}
  for(int v=0;v<n;v++)if(col[v]==t){auto c2=col;for(int w=0;w<n;w++)c2[w]=2*c2[w]+1;c2[v]--; // individualise
     vector<int>u=c2;sort(u.begin(),u.end());u.erase(unique(u.begin(),u.end()),u.end());for(auto&x:c2)x=lower_bound(u.begin(),u.end(),x)-u.begin();
     rec(b,c2,n);}}
static B canon(B b){vector<int>m(64,-1);int n=0;for(auto&f:b){for(auto&x:f){if(m[x]<0)m[x]=n++;x=m[x];}sort(f.begin(),f.end());}if(b.empty())return b;have=false;rec(b,vector<int>(n,0),n);return best;}
int main(int c,char**a){int S=atoi(a[1]);int cap=atoi(a[2]);
 map<B,int> V;map<B,pair<B,string>> P;deque<B>q;long upd=0;
 auto push=[&](const B&b,int v,const B&from,string s){B k=canon(b);auto it=V.find(k);if(it==V.end()||it->second<v){V[k]=v;P[k]={from,s};q.push_back(k);upd++;
   if(v>cap){printf("VALUE OVER CAP %d\n",v);B x=k;for(int i=0;i<60;i++){printf("val %d :",V[x]);for(auto&f:x)printf(" %d%d%d%d",f[0],f[1],f[2],f[3]);auto p=P[x];printf("  <- %s\n",p.second.c_str());if(p.second=="seed")break;x=p.first;}exit(0);}}};
 function<void(B,int,const B&,string)> fold=[&](B b,int v,const B&from,string s){ // all optional cancellations
   sort(b.begin(),b.end());if((int)b.size()<=S)push(b,v,from,s);
   for(size_t i=0;i+1<b.size();i++)if(b[i]==b[i+1]&&(i==0||b[i-1]!=b[i])){B d=b;d.erase(d.begin()+i,d.begin()+i+2);fold(d,v,from,s);}};
 vector<vector<unsigned char>> seeds={{0,0,0,0,0},{0,0,0,0,1},{0,0,0,1,1},{0,0,0,1,2},{0,0,1,1,2},{0,0,1,2,3},{0,1,2,3,4}};
 for(auto&s:seeds){B b;for(int i=0;i<5;i++){F f;int k=0;for(int j=0;j<5;j++)if(j!=i)f[k++]=s[j];b.push_back(f);}int n=*max_element(s.begin(),s.end())+1;fold(b,4*n-3,{},"seed");}
 while(!q.empty()){B b=q.front();q.pop_front();if(b.empty())continue;int v=V[b];int n=0;for(auto&f:b)for(auto x:f)n=max(n,x+1);
  for(size_t i=0;i<b.size();i++){if(i&&b[i]==b[i-1])continue;for(int y=0;y<=n;y++){B d=b;F f=b[i];d.erase(d.begin()+i);for(int j=0;j<4;j++){F g=f;g[j]=y;sort(g.begin(),g.end());d.push_back(g);}
    char s[64];sprintf(s,"%d%d%d%d+%d",f[0],f[1],f[2],f[3],y);fold(d,v-3+(y==n?4:0),b,s);}}}
 printf("S=%d states=%zu updates=%ld; stabilised (no positive cycle)\n",S,V.size(),upd);
 map<pair<int,int>,pair<int,B>>M;for(auto&[b,v]:V){set<int>u;for(auto&f:b)for(auto x:f)u.insert(x);auto k=make_pair((int)b.size(),(int)u.size());if(!M.count(k)||M[k].first<v)M[k]={v,b};}
 for(auto&[k,e]:M){printf("s=%d t=%d max=%d :",k.first,k.second,e.first);for(auto&f:e.second)printf(" %d%d%d%d",f[0],f[1],f[2],f[3]);puts("");}
}
