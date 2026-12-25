// For each e in [lo,hi]: enumerate ALL closed sets S in Z/e with 0 in S (x,y in S => x+y in S or x-y in S),
// check the Main Lemma (trivial stabiliser => |S\-S|<=1), and check Conjecture 5.8 directly on all
// pairs (C,R) of closed sets of equal size p>=2 (C and R must be closed by Lemma L2 of the writeup,
// and C u -C = R u -R by Lemma L1, so only pairs in the same bucket are tested).
#include <bits/stdc++.h>
using namespace std;
int e; vector<int> ord_; vector<int> st; vector<int> in; vector<vector<char>> sets; long bad=0;
bool consistent(int v){
  if(st[v]==1){ in.push_back(v);
    for(int x:in){ int pr[2][2]={{x,v},{v,x}};
      for(auto&p:pr){int s=(p[0]+p[1])%e,d=(p[0]-p[1]+e)%e; if(st[s]==0&&st[d]==0){in.pop_back();return false;}}}
    in.pop_back(); return true; }
  for(int x:in) for(int y:in){int s=(x+y)%e,d=(x-y+e)%e; if((s==v||d==v)&&st[s]==0&&st[d]==0) return false;}
  return true;
}
void rec(int k){
  if(k==e){ sets.push_back(vector<char>(st.begin(),st.end())); return; }
  int v=ord_[k];
  for(int b=1;b>=0;b--){ st[v]=b; if(consistent(v)){ if(b) in.push_back(v); rec(k+1); if(b) in.pop_back(); } }
  st[v]=-1;
}
int main(int c,char**argv){ for(e=atoi(argv[1]);e<=atoi(argv[2]);e++){
  ord_.clear(); for(int i=0;i<=e/2;i++){ord_.push_back(i); if(i&&2*i!=e) ord_.push_back(e-i);}
  st.assign(e,-1); st[0]=1; in.assign(1,0); sets.clear(); rec(1);
  long mlbad=0, cbad=0, pairs=0;
  vector<vector<int>> L(sets.size());
  for(size_t i=0;i<sets.size();i++){ auto&S=sets[i]; for(int x=0;x<e;x++) if(S[x]) L[i].push_back(x);
    bool triv=true; for(int h=1;h<e&&triv;h++){bool ok=true; for(int s:L[i]) if(!S[(s+h)%e]){ok=false;break;} if(ok) triv=false;}
    int A=0; for(int s:L[i]) if(!S[(e-s)%e]) A++;
    if(triv&&A>1) mlbad++; }
  // bucket by (size, U = S u -S); by Lemma L1 a solution pair has equal U and equal size
  map<pair<int,vector<char>>,vector<int>> bucket;
  for(size_t i=0;i<sets.size();i++){ vector<char> U(e); for(int x:L[i]){U[x]=1;U[(e-x)%e]=1;}
    bucket[{(int)L[i].size(),U}].push_back(i); }
  for(auto&kv:bucket) for(int i:kv.second) for(int j:kv.second){
    auto&C=sets[i]; auto&R=sets[j]; int n=L[i].size(); if(n<2) continue;
    bool ok=true;
    for(int cc:L[i]){ for(int r:L[j]){int s=(cc+r)%e,d=(cc-r+e)%e,d2=(r-cc+e)%e;
        if(!((C[s]&&R[s])||(C[d]&&R[d2]))){ok=false;break;}} if(!ok)break;}
    if(!ok) continue; pairs++;
    bool a=(C==R), b=true; for(int x=0;x<e;x++) if(R[x]!=C[(e-x)%e]) {b=false;break;}
    if((n%2&&!(a&&b))||(n%2==0&&!(a||b))) cbad++; }
  printf("e=%d closed=%zu MainLemmaViol=%ld HPairs=%ld Conj58Viol=%ld\n",e,sets.size(),mlbad,pairs,cbad); fflush(stdout);} }
