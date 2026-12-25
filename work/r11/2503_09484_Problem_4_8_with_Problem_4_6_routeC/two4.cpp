// Search: path with x + 1 + m + 1 + y vertices, two marked vertices u,w each carrying a leaf and a leg of length p (at u), q (at w).
// CPET test: all types with <=2 distinct part sizes as filter, then every partition.
#include <bits/stdc++.h>
using namespace std;
int X,M,Y,Pp,Q,n; int cnt[512]; vector<int> keys; int stage;
unordered_set<string> seen; 
// legs from outside: 0:x 1:p 2:leaf(u) 3:y 4:q 5:leaf(w); then the middle: component of u has deficit du.., etc.
bool mid(int cu,int cw){ // cu = 1+left of legs at u, cw same; middle M free vertices in between
  // either one part contains all u..w, or pieces: part u of size cu+i, then parts, then part w of size cw+j
  int left=0;for(int k:keys)left+=cnt[k];
  if(left==1)return true;
  for(size_t a=0;a<keys.size();a++){int k=keys[a];if(!cnt[k]||k<cu||k-cu>M)continue;cnt[k]--;
    for(size_t b=0;b<keys.size();b++){int l=keys[b];if(!cnt[l]||l<cw||k-cu+l-cw>M)continue;cnt[k]++;return true;}
    cnt[k]++;}
  return false;}
int len(int i){return i==0?X:i==1?Pp:i==2?1:i==3?Y:i==4?Q:1;}
bool rec(int i,int left,int cu,int cw){
  if(i==6)return mid(cu,cw);
  string key;key.reserve(keys.size()*2+4);key+=char(i);key+=char(left);key+=char(cu);key+=char(cw);for(int k:keys)key+=char(cnt[k]);
  if(!seen.insert(key).second)return false;
  for(int j=keys.size()-1;j>=0;j--){int k=keys[j];if(k<=left&&cnt[k]){cnt[k]--;bool r=rec(i,left-k,cu,cw);cnt[k]++;if(r)return true;}}
  if(i<3)cu+=left;else cw+=left;
  return rec(i+1,i<5?len(i+1):0,cu,cw);}
bool test(const vector<int>&lam){keys.clear();for(int x:lam)cnt[x]=0;for(int x:lam){if(!cnt[x])keys.push_back(x);cnt[x]++;}sort(keys.begin(),keys.end());seen.clear();return rec(0,X,1,1);}
bool all(int r,int mx,vector<int>&p){if(!r)return test(p);for(int k=min(r,mx);k>=1;k--){p.push_back(k);bool g=all(r-k,k,p);p.pop_back();if(!g)return false;}return true;}
int main(int c,char**v){int lo=atoi(v[1]),hi=atoi(v[2]),pm=atoi(v[3]);
 for(n=lo;n<=hi;n++){vector<vector<int>> bad;long tot=0,surv=0;
  vector<vector<int>> types;for(int y=2;y<=n;y++){for(int x=1;x<=y;x++)for(int q=1;q*y<=n;q++)if((n-q*y)%x==0&&(x<y||q*y==n)){vector<int>t(q,y);if(x<y)for(int i=0;i<(n-q*y)/x;i++)t.push_back(x);types.push_back(t);}}
  sort(types.begin(),types.end(),[](auto&a,auto&b){return a[0]<b[0];});
  for(Pp=1;Pp<=pm;Pp++)for(Q=1;Q<=pm;Q++)for(X=Pp;X<n;X++)for(Y=max(X,Q);X+Y+Pp+Q+4<=n;Y++){M=n-X-Y-Pp-Q-4;tot++;
    bool g=true;for(size_t i=0;i<bad.size();i++)if(!test(bad[i])){g=false;if(i)swap(bad[i],bad[i/2]);break;}
    if(!g)continue;
    for(auto&t:types)if(!test(t)){bad.push_back(t);g=false;break;}
    if(!g)continue;surv++;
    vector<int>p;bool f=all(n,n,p);printf("n=%d u: 1,%d,%d mid %d w: 1,%d,%d  %s\n",n,Pp,X,M,Q,Y,f?"CPET":"fails");fflush(stdout);}
  fprintf(stderr,"n=%d tried %ld filter survivors %ld\n",n,tot,surv);}}
