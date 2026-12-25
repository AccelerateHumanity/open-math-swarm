// relative permutations between tangled words (same P,x), then look for universal transversal C (clique of size n-1)
#include <bits/stdc++.h>
using namespace std; typedef vector<int> V; int n; int lt[16];
void ins(V&s,int t){ s.push_back(t); for(int i=s.size()-1;i>0;i--){int y=s[i-1]; if(lt[t]>>y&1){s[i]=t;t=y;} else s[i]=y;} s[0]=t;}
bool tangled(const V&w,int x){int x0=w.back(); if(lt[x0])return 0; if(!(lt[x]>>x0&1))return 0; V s; for(size_t i=0;i+1<w.size();i++)ins(s,w[i]); ins(s,x); return lt[s[0]]>>x0&1;}
vector<V> perms; map<V,int> idx; vector<char> bad;
vector<int> good; vector<vector<int>> byl; vector<int> cur; long cnt=0;
int rel(int a,int b){ // a^{-1} b
 int k=n-1; V r(k),inv(k); for(int i=0;i<k;i++)inv[perms[a][i]]=i; for(int i=0;i<k;i++)r[i]=inv[perms[b][i]]; return idx[r];}
void rec(int l){ if(l<0){ if(cnt++<12){for(int c:cur){for(int q:perms[c])printf("%d",q);printf(" ");}puts("");} return;} if(cnt>200000)return;
 for(int g:byl[l]){bool ok=1; for(int c:cur)if(bad[rel(c,g)]||bad[rel(g,c)]){ok=0;break;} if(ok){cur.push_back(g);rec(l-1);cur.pop_back();}}}
int main(int c,char**v){ n=atoi(v[1]); int m=n*(n-1)/2; set<V> seen;
 vector<pair<int,int>>pr; for(int j=0;j<n;j++)for(int i=0;i<j;i++)pr.push_back({i,j});
 V p0(n-1);iota(p0.begin(),p0.end(),0); do{idx[p0]=perms.size();perms.push_back(p0);}while(next_permutation(p0.begin(),p0.end())); bad.assign(perms.size(),0);
 for(long M=0;M<(1L<<m);M++){ memset(lt,0,sizeof lt); for(int k=0;k<m;k++)if(M>>k&1)lt[pr[k].second]|=1<<pr[k].first;
  bool ok=1; for(int j=0;j<n&&ok;j++)for(int i=0;i<j;i++)if((lt[j]>>i&1)&&(lt[i]&~lt[j])){ok=0;break;} if(!ok)continue;
  // cheap dedupe: canonical over perms (n<=6) 
  if(n<=6){V p(n);iota(p.begin(),p.end(),0);V best; do{V r(n);for(int a=0;a<n;a++){int q=0;for(int b=0;b<n;b++)if(lt[p[a]]>>p[b]&1)q|=1<<b;r[a]=q;} if(best.empty()||r<best)best=r;}while(next_permutation(p.begin(),p.end())); if(!seen.insert(best).second)continue;}
  if(n>6){ vector<unsigned long>h(n,1); for(int r=0;r<4;r++){vector<unsigned long>g(n);for(int a=0;a<n;a++){unsigned long d=0,u=0;for(int b=0;b<n;b++){if(lt[a]>>b&1){unsigned long z=h[b]*0x9E3779B97F4A7C15ul;z^=z>>29;d+=z*z+z;} if(lt[b]>>a&1){unsigned long z=h[b]*0xD6E8FEB86659FD93ul;z^=z>>31;u+=z*z+3*z;}} g[a]=(h[a]*31+d)*0xBF58476D1CE4E5B9ul+(u^(u>>17))*7;} h=g;} sort(h.begin(),h.end()); V key; for(auto z:h){key.push_back((int)z);key.push_back((int)(z>>32));} if(!seen.insert(key).second)continue;}
  for(int x=0;x<n;x++){ int um=0;for(int i=0;i<n;i++)if((lt[x]>>i&1)&&!lt[i])um++; if(um<2)continue; V nm;for(int i=0;i<n;i++)if(i!=x)nm.push_back(i);
   vector<int>T; for(size_t a=0;a<perms.size();a++){V w;for(int q:perms[a])w.push_back(nm[q]); if(tangled(w,x))T.push_back(a);} 
   for(int a:T)for(int b:T)if(perms[a].back()!=perms[b].back())bad[rel(a,b)]=1; }}
 int g=0; byl.resize(n-1); for(size_t a=0;a<perms.size();a++)if(perms[a].back()!=n-2){ if(!bad[a]){g++;} }
 for(size_t a=0;a<perms.size();a++)byl[perms[a].back()].push_back(a);
 printf("posets %zu\n",seen.size()); printf("n=%d never-occurring relative perms: %d of %zu\n",n,g,perms.size());
 for(size_t a=0;a<perms.size();a++)if(perms[a].back()!=n-2&&!bad[a]&&g<100){for(int q:perms[a])printf("%d",q);printf(" ");}puts("");
 { // takeout family conflicts
  int k=n-1; vector<int>t; for(int i=0;i<k;i++){V r; for(int j=0;j<k;j++)if(j!=i)r.push_back(j); r.push_back(i); t.push_back(idx[r]);} for(int i=0;i<k;i++)for(int j=0;j<k;j++)if(i!=j&&bad[rel(t[i],t[j])])printf("takeout conflict %d %d\n",i,j);
  t.clear(); for(int i=0;i<k;i++){V r; for(int j=0;j<k;j++)r.push_back(j); swap(r[i],r[k-1]); t.push_back(idx[r]);} for(int i=0;i<k;i++)for(int j=0;j<k;j++)if(i!=j&&bad[rel(t[i],t[j])])printf("swap conflict %d %d\n",i,j);}
 cur={ (int)0 }; rec(n-3); printf("transversals %ld\n",cnt);}
