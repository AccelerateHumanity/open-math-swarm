// Block-count game of G_k on a single cluster surrounded by infinite fresh territory (b1 s1 b1 s1 ...).
// P1 restricted: span within core extended by at most E fresh tokens each side; win within D rounds.
// Any win found is a genuine P1 win in G_k (P2 gets all options in the span).
#include <bits/stdc++.h>
using namespace std;
int K,E; long long nodes=0;
map<pair<string,int>,char> memo; // (state, depth) -> win
string canon(string s){
  size_t i=0; while(i+2<s.size() && s[i]==1 && s[i+1]==1) i+=2;
  size_t j=s.size(); while(j>=i+3 && s[j-1]==1 && s[j-2]==1) j-=2;
  s=s.substr(i,j-i); string r(s.rbegin(),s.rend()); return min(s,r);
}
string fuse(const string&s,int t){ string r=s.substr(0,t-1); r.push_back((char)min<int>(K,s[t-1]+s[t]+s[t+1])); r+=s.substr(t+2); return r;}
bool win(const string& s0,int d);
bool tryspan(const string&s,int i,int j,int d){
  string c=s; c[i]--; c[j]--; int rem=K-2;
  function<bool(int,int)> rec=[&](int p,int left)->bool{
    if(left==0){ for(int t=i;t<=j;t++) if(t&1){ if(!win(fuse(c,t),d-1)) return false;} return true; }
    if(p>j) return false;
    for(int u=min<int>(left,c[p]);u>=0;u--){ c[p]-=u; bool ok=rec(p+1,left-u); c[p]+=u; if(ok) return true;}
    return false; };
  return rec(i,rem);
}
bool win(const string& s0,int d){
  for(size_t i=0;i<s0.size();i+=2) if(s0[i]>=K) return true;
  if(d==0) return false;
  string s=canon(s0);
  for(int dd=d; dd<=d; dd++){}
  auto key=make_pair(s,d); auto it=memo.find(key); if(it!=memo.end()) return it->second;
  // also if known win at smaller depth
  for(int dd=1; dd<d; dd++){ auto it2=memo.find(make_pair(s,dd)); if(it2!=memo.end()&&it2->second) return true; }
  nodes++;
  string x; for(int q=0;q<2*E;q++) x.push_back(1); x+=s; for(int q=0;q<2*E;q++) x.push_back(1);
  int n=x.size(); bool res=false;
  for(int len=1;len<n&&!res;len++) for(int i=0;i+len<n&&!res;i++){int j=i+len;
    if(!x[i]||!x[j]) continue; int sum=0; for(int p=i;p<=j;p++) sum+=x[p]; if(sum<K) continue;
    if(tryspan(x,i,j,d)) res=true; }
  memo[key]=res; return res;
}
int main(int argc,char**argv){ K=atoi(argv[1]); E=atoi(argv[2]); int D=atoi(argv[3]);
  string st; for(int a=4;a<argc;a++) st.push_back((char)atoi(argv[a])); if(st.empty()) st=string(1,1);
  for(int d=1; d<=D; d++){ bool r=win(st,d); printf("k=%d E=%d depth=%d P1wins=%d states=%zu\n",K,E,d,(int)r,memo.size()); fflush(stdout); if(r) break; } }
