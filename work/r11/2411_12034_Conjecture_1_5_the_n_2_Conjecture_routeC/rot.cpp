// E(sigma): successive insertion; a new letter slides left, exchanging role when it meets a smaller element.
// tests: |T_x|<=(n-2)!, and #tangled in each cyclic class of words on P\x
#include <bits/stdc++.h>
using namespace std; typedef vector<int> V; int n; int lt[16]; // lt[a]=mask of elements below a
void ins(V&s,int t){ s.push_back(t); for(int i=s.size()-1;i>0;i--){int y=s[i-1]; if(lt[t]>>y&1){s[i]=t;t=y;} else s[i]=y;} s[0]=t;}
bool tangled(const V&w,int x){ // w word on P\x, last letter x0
 int x0=w.back(); if(lt[x0])return 0; if(!(lt[x]>>x0&1))return 0; V s; for(size_t i=0;i+1<w.size();i++)ins(s,w[i]); ins(s,x); return lt[s[0]]>>x0&1;}
int main(int c,char**v){ n=atoi(v[1]); int m=n*(n-1)/2; long np=0,badc=0,badr=0; set<vector<int>> seen; map<int,long> hist;
 long f=1;for(int i=2;i<=n-2;i++)f*=i;
 vector<pair<int,int>>pr; for(int j=0;j<n;j++)for(int i=0;i<j;i++)pr.push_back({i,j});
 for(long M=0;M<(1L<<m);M++){ memset(lt,0,sizeof lt); for(int k=0;k<m;k++)if(M>>k&1)lt[pr[k].second]|=1<<pr[k].first;
  bool ok=1; for(int j=0;j<n&&ok;j++)for(int i=0;i<j;i++)if((lt[j]>>i&1)&&(lt[i]&~lt[j])){ok=0;break;} if(!ok)continue;
  // canonical form
  V p(n);iota(p.begin(),p.end(),0);vector<int>best; do{vector<int>r(n);for(int a=0;a<n;a++){int q=0;for(int b=0;b<n;b++)if(lt[p[a]]>>p[b]&1)q|=1<<b;r[a]=q;} if(best.empty()||r<best)best=r;}while(next_permutation(p.begin(),p.end()));
  if(!seen.insert(best).second)continue; np++;
  for(int x=0;x<n;x++){ if(__builtin_popcount(lt[x])<1)continue; V w;for(int i=0;i<n;i++)if(i!=x)w.push_back(i); map<V,int>cl; long T=0;
   do{ if(tangled(w,x)){T++; V r=w; rotate(r.begin(),min_element(r.begin(),r.end()),r.end()); cl[r]++;} }while(next_permutation(w.begin(),w.end()));
   int um=0;for(int i=0;i<n;i++)if((lt[x]>>i&1)&&!lt[i])um++;
   if(T>f||((T==f)!=(um==1)))badc++; int mx=0;for(auto&a:cl)mx=max(mx,a.second); hist[mx]++; if(mx>1){ if(badr++<3){printf("rot fails x=%d T=%ld lt:",x,T);for(int i=0;i<n;i++)printf(" %d",lt[i]);puts("");}}
  }}
 printf("n=%d posets=%ld conjfail=%ld rotfail=%ld\n",n,np,badc,badr); for(auto&h:hist)printf("max %d: %ld\n",h.first,h.second);}
