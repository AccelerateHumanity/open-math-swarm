// Reiner Conj 6.9 (2607.21420): mu(I,J)=0 for non-facial, +-1 for facial intervals of B(n,d). usage: n d depth seconds [all]
#include <bits/stdc++.h>
using namespace std; typedef unsigned __int128 B; typedef unsigned long long ull;
struct H{size_t operator()(const B&b)const{ull x=(ull)b*0x9E3779B97F4A7C15ull^((ull)(b>>64)+0x1234567)*0xC2B2AE3D27D4EB4Full;return x^(x>>29);}};
int n,d,m;vector<vector<int>>pk;vector<vector<pair<int,int>>>in;vector<B>pm;
int main(int c,char**v){n=atoi(v[1]);d=atoi(v[2]);int dep=atoi(v[3]);double T=atof(v[4]);bool all=c>5;mt19937_64 R(c>5?1:time(0));
 map<int,int>id;vector<int>S;auto subs=[&](int k){vector<int>r;vector<int>p(k);function<void(int,int,int)>f=[&](int i,int st,int ms){if(i==k){r.push_back(ms);return;}for(int x=st;x<n;x++)f(i+1,x+1,ms|1<<x);};f(0,0,0);return r;};
 S=subs(d+1);m=S.size();for(int i=0;i<m;i++)id[S[i]]=i;in.resize(m);
 for(int K:subs(d+2)){vector<int>p;for(int x=n-1;x>=0;x--)if(K>>x&1)p.push_back(id[K^(1<<x)]);B b=0;for(size_t i=0;i<p.size();i++){in[p[i]].push_back({(int)pk.size(),(int)i});b|=(B)1<<p[i];}pk.push_back(p);pm.push_back(b);}
 auto has=[&](B X,int i){return (int)(X>>i&1);};
 auto canadd=[&](B X,int i){if(has(X,i))return false;for(auto[q,pos]:in[i]){auto&p=pk[q];int L=p.size();int cnt=0;for(int e:p)cnt+=has(X,e);if(cnt==0){if(pos!=0&&pos!=L-1)return false;}else if(cnt==L-1)continue;else if(has(X,p[0])){if(pos!=cnt)return false;}else if(pos!=L-1-cnt)return false;}return true;};
 auto facial=[&](B I,B J){B D=J&~I;for(B b:pm){B x=D&b;if(x&&(x&(x-1))&&x!=b)return false;}return true;};
 vector<B>starts;if(all){unordered_set<B,H>seen;vector<B>q={0};seen.insert(0);for(size_t i=0;i<q.size();i++){for(int e=0;e<m;e++)if(canadd(q[i],e)){B y=q[i]|(B)1<<e;if(seen.insert(y).second)q.push_back(y);}if(q.size()>40000000){puts("big");return 0;}}printf("|B(%d,%d)|=%zu\n",n,d,q.size());fflush(stdout);starts=q;}
 auto t0=clock();long iv=0,fac=0,bad=0,st=0;size_t si=0;
 if(all)shuffle(starts.begin(),starts.end(),R);
 while((clock()-t0)/double(CLOCKS_PER_SEC)<T){B I;if(all){if(si==starts.size()){puts("ALL starts done");break;}I=starts[si++];}else{I=0;int len=R()%m;for(int s=0;s<len;s++){vector<int>o;for(int e=0;e<m;e++)if(canadd(I,e))o.push_back(e);if(o.empty())break;I|=(B)1<<o[R()%o.size()];}}
  st++;vector<B>el={I};vector<int>mu={1};vector<vector<int>>D={{0}};size_t lo=0;
  for(int r=1;r<=dep;r++){size_t hi=el.size();if(lo==hi)break;unordered_map<B,int,H>ix;vector<vector<int>>low;
   for(size_t a=lo;a<hi;a++)for(int e=0;e<m;e++)if(canadd(el[a],e)){B y=el[a]|(B)1<<e;auto it=ix.find(y);int k;if(it==ix.end()){k=low.size();ix[y]=k;low.push_back({});el.push_back(y);}else k=it->second;low[k].push_back(a);}
   for(size_t k=0;k<low.size();k++){vector<int>u;for(int a:low[k]){u.insert(u.end(),D[a].begin(),D[a].end());}sort(u.begin(),u.end());u.erase(unique(u.begin(),u.end()),u.end());int s=0;for(int a:u)s+=mu[a];int M=-s;B J=el[hi+k];bool f=facial(I,J);iv++;fac+=f;if(f!=(M!=0)||abs(M)>1){if(!bad++){printf("COUNTEREXAMPLE? facial=%d mu=%d rank %d I=",f,M,r);for(int i=0;i<m;i++)if(has(I,i))printf("%d ",S[i]);printf("| J-I=");for(int i=0;i<m;i++)if(has(J&~I,i))printf("%d ",S[i]);puts("");fflush(stdout);}}
    mu.push_back(M);if(M)u.push_back(hi+k);D.push_back(u);}
   lo=hi;if(el.size()>1500000)break;}
 }
 printf("n=%d d=%d starts %ld intervals %ld facial %ld bad %ld\n",n,d,st,iv,fac,bad);}
