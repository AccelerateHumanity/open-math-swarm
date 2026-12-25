// Exact solver for the block-count form of G_k, Player 1 restricted to numbers 1..N (N odd).
// Tokens: index 0,2,4,.. blocks (count of free numbers), odd indices open evens (0/1 free).
#include <bits/stdc++.h>
using namespace std;
int K; long long nodes=0;
unordered_map<string,char> memo;
string canon(string s){ // trim zero tokens at both ends keeping block/sep alignment, reflect
  // remove leading: pairs (block0,sep?) can't be trimmed if sep value 1. trim leading zero tokens in pairs
  size_t i=0; while(i+2<s.size() && s[i]==0 && s[i+1]==0) i+=2;
  size_t j=s.size(); while(j>=i+3 && s[j-1]==0 && s[j-2]==0) j-=2;
  s=s.substr(i,j-i);
  string r(s.rbegin(),s.rend()); return min(s,r);
}
string fuse(const string&s,int t){ string r=s.substr(0,t-1); r.push_back((char)min<int>(K,s[t-1]+s[t]+s[t+1])); r+=s.substr(t+2); return r;}
bool win(const string& s0);
// enumerate removals: in span [i,j], at least 1 at i and 1 at j, k-2 more inside
bool tryspan(const string&s,int i,int j){
  string c=s; c[i]--; c[j]--; int rem=K-2;
  // distribute rem units over positions i..j with capacity c
  vector<int> pos; for(int p=i;p<=j;p++) pos.push_back(p);
  function<bool(int,int,string&)> rec=[&](int idx,int left,string&cur)->bool{
    if(left==0){
      for(int t=i;t<=j;t++) if(t&1){ if(!win(fuse(cur,t))) return false; }
      return true;
    }
    if(idx==(int)pos.size()) return false;
    int p=pos[idx];
    for(int u=min<int>(left,cur[p]);u>=0;u--){ cur[p]-=u; bool ok=rec(idx+1,left-u,cur); cur[p]+=u; if(ok) return true;}
    return false;
  };
  return rec(0,rem,c);
}
bool win(const string& s0){
  for(size_t i=0;i<s0.size();i+=2) if(s0[i]>=K) return true;
  string s=canon(s0);
  auto it=memo.find(s); if(it!=memo.end()) return it->second;
  nodes++;
  bool res=false; int n=s.size();
  int tot=0; for(char x:s) tot+=x; 
  if(tot>=K)
  for(int len=2;len<n && !res;len++) for(int i=0;i+len<n && !res;i++){ int j=i+len;
     if(s[i]==0||s[j]==0) continue; if(i==j) continue;
     int sum=0; for(int p=i;p<=j;p++) sum+=s[p]; if(sum<K) continue;
     if(i==j-0) continue;
     if(tryspan(s,i,j)) res=true; }
  // spans with i==j impossible unless block (win handled). span length1 (i,i+1)
  if(!res) for(int i=0;i+1<n&&!res;i++){int j=i+1; if(s[i]&&s[j]&&s[i]+s[j]>=K && tryspan(s,i,j)) res=true;}
  memo[s]=res; return res;
}
int main(int argc,char**argv){ K=atoi(argv[1]); int N=atoi(argv[2]);
  string s; for(int x=1;x<=N;x++) s.push_back(1); // numbers 1..N: odd->block(1), even->sep(1)
  bool r=win(s); printf("k=%d N=%d P1wins=%d states=%zu\n",K,N,(int)r,memo.size()); }
