// explore realizable "apex structures": each triple acute(0) or apex index; canonical under S_n
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef __int128 LL;
int n; mt19937_64 R; 
struct P{long long x,y;};
int T[7][7][7];int nt;vector<array<int,3>> tr;vector<vector<int>> perms;
// state: 0 acute, else 1+position of apex vertex in sorted triple
bool st(const P*p,int*s){for(int t=0;t<nt;t++){s[t]=0;for(int k=0;k<3;k++){auto&a=p[tr[t][k]],&b=p[tr[t][(k+1)%3]],&c=p[tr[t][(k+2)%3]];
 LL d=(LL)(b.x-a.x)*(c.x-a.x)+(LL)(b.y-a.y)*(c.y-a.y);if(d==0)return false; if(d<0)s[t]=k+1;}
 auto&a=p[tr[t][0]],&b=p[tr[t][1]],&c=p[tr[t][2]]; {LL o=(LL)(b.x-a.x)*(c.y-a.y)-(LL)(b.y-a.y)*(c.x-a.x);if(o==0)return false;if(o>0)s[t]+=4;}}
 return true;}
struct Mp{int first;array<int,8>second;};vector<vector<Mp>> pm;
u64 canon(const int*s){u64 best=~0ull;for(auto&m:pm){for(int f=0;f<8;f+=4){u64 v=0;for(int t=0;t<nt;t++)v|=(u64)m[t].second[s[t]^f]<<(3*(nt-1-m[t].first));best=min(best,v);}}return best;}
int main(int c,char**v){n=atoi(v[1]);double secs=atof(v[2]);R.seed(atoi(v[3]));
for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++){int q=tr.size();tr.push_back({i,j,k});int a[3]={i,j,k};sort(a,a+3);do T[a[0]][a[1]][a[2]]=q;while(next_permutation(a,a+3));}
nt=tr.size();vector<int>p(n);iota(p.begin(),p.end(),0);do{vector<Mp>m;for(auto&t:tr){int a[3]={p[t[0]],p[t[1]],p[t[2]]};int q=T[a[0]][a[1]][a[2]];array<int,8>z;z[0]=0;int par=((a[0]>a[1])+(a[0]>a[2])+(a[1]>a[2]))%2;for(int k=0;k<3;k++)for(int l=0;l<3;l++)if(tr[q][l]==a[k])z[k+1]=l+1;for(int w=0;w<4;w++)z[w+4]=z[w]+(par?0:4);if(par)for(int w=0;w<4;w++)z[w]+=4;m.push_back({q,z});}pm.push_back(m);}while(next_permutation(p.begin(),p.end()));
unordered_map<u64,array<P,7>> S;unordered_map<u64,u64> cache;vector<u64> keys;
auto add=[&](array<P,7>&a){int s[40];if(!st(a.data(),s))return false;u64 raw=0;for(int t=0;t<nt;t++)raw=raw*8+s[t];if(cache.count(raw))return false;u64 k=canon(s);if(cache.size()<20000000)cache[raw]=k;if(S.count(k))return false;S[k]=a;keys.push_back(k);return true;};
auto rnd=[&](double r){return (long long)llround(r*(2*(R()>>11)*0x1p-53-1));};
double M=1e9;long it=0;auto t0=chrono::steady_clock::now();long last=0;
while(1){it++;if(it%4096==0&&chrono::duration<double>(chrono::steady_clock::now()-t0).count()>secs)break;
 array<P,7>a;if(keys.empty()||R()%50==0){for(int i=0;i<n;i++)a[i]={rnd(M),rnd(M)};}
 else{ // favour recent
  size_t K=keys.size();size_t i=(R()%2)?R()%K:K-1-R()%min<size_t>(K,200);a=S[keys[i]];int m=1+R()%2;while(m--){int j=R()%n;int w=R()%4;double r=exp((R()>>11)*0x1p-53*log(M));
   if(w<=1){a[j].x+=rnd(r);a[j].y+=rnd(r);}
   else if(w==2){int k=R()%n;a[j].x=a[k].x+rnd(r);a[j].y=a[k].y+rnd(r);}
   else{int k=R()%n,l=R()%n;if(k==l)continue;double r2=min(r,1e6);if(R()%2){double cx=(a[k].x+a[l].x)/2.,cy=(a[k].y+a[l].y)/2.,rr=hypot(a[k].x-a[l].x,a[k].y-a[l].y)/2,th=(R()>>11)*0x1p-53*6.283185307;a[j]={(long long)(cx+rr*cos(th))+rnd(r2),(long long)(cy+rr*sin(th))+rnd(r2)};}
     else{double u=((R()>>11)*0x1p-53*2-1)*2;a[j]={(long long)(a[k].x-u*(a[l].y-a[k].y))+rnd(r2),(long long)(a[k].y+u*(a[l].x-a[k].x))+rnd(r2)};}}}
   bool ok=1;for(int j=0;j<n;j++)if(llabs(a[j].x)>4*M||llabs(a[j].y)>4*M)ok=0;if(!ok)continue;}
 if(add(a))last=it;}
fprintf(stderr,"n=%d iters %ld classes %zu last new at %ld\n",n,it,S.size(),last);
for(auto&k:keys){int s[40];auto&a=S[k];printf("%llu",k);for(int i=0;i<n;i++)printf(" %lld %lld",a[i].x,a[i].y);puts("");}}
