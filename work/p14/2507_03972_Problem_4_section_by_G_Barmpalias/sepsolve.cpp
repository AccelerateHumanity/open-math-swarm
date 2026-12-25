// P1 restricted to playing k unplayed open evens (separator tokens of value 1); otherwise as infsolve.
#include <bits/stdc++.h>
using namespace std;
int K,E;
unordered_map<string,int> memo; // state -> max depth known losing (positive) or -depth winning
string canon(string s){
  size_t i=0; while(i+2<s.size() && s[i]==1 && s[i+1]==1) i+=2;
  size_t j=s.size(); while(j>=i+3 && s[j-1]==1 && s[j-2]==1) j-=2;
  s=s.substr(i,j-i); string r(s.rbegin(),s.rend()); return min(s,r);
}
string fuse(const string&s,int t){ string r=s.substr(0,t-1); r.push_back((char)min<int>(K,s[t-1]+s[t]+s[t+1])); r+=s.substr(t+2); return r;}
bool win(const string& s0,int d){
  for(size_t i=0;i<s0.size();i+=2) if(s0[i]>=K) return true;
  if(d==0) return false;
  string s=canon(s0);
  auto it=memo.find(s); if(it!=memo.end()){ int v=it->second; if(v<0 && -v<=d) return true; if(v>0 && v>=d) return false; }
  string x; for(int q=0;q<2*E;q++) x.push_back(1); x+=s; for(int q=0;q<2*E;q++) x.push_back(1);
  vector<int> fs; for(int p=1;p<(int)x.size();p+=2) if(x[p]) fs.push_back(p);
  int m=fs.size(); bool res=false; vector<int> idx(K);
  // choose K of fs: combinations
  function<bool(int,int)> rec=[&](int st,int c)->bool{
    if(c==K){ string y=x; for(int q:idx) y[q]=0; int i=idx[0], j=idx[K-1];
      for(int t=i;t<=j;t+=2){ if(!win(fuse(y,t),d-1)) return false;} return true; }
    for(int a=st;a<m;a++){ idx[c]=fs[a]; if(rec(a+1,c+1)) return true; } return false; };
  res=rec(0,0);
  memo[s]= res? -d : d; return res;
}
int main(int argc,char**argv){ K=atoi(argv[1]); E=atoi(argv[2]); int D=atoi(argv[3]);
  string st; for(int a=4;a<argc;a++) st.push_back((char)atoi(argv[a])); if(st.empty()) st=string(1,1);
  for(int d=1; d<=D; d++){ bool r=win(st,d); printf("k=%d E=%d depth=%d P1wins=%d states=%zu\n",K,E,d,(int)r,memo.size()); fflush(stdout); if(r) break; } }
