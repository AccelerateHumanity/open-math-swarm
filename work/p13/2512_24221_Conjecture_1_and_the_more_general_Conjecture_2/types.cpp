// Exact quotient of rooted trees by a congruence for Node-Kayles. See writeup.md.
// A rooted graph (R,r) is stored as (p,q,V,M): p=g(R-r), q=g(R-N[r]),
// V={g(R-N[x]) : x child of r}, M={(c,R'): a move at distance>=2 leaves component R' of r and nimber c}.
#include <bits/stdc++.h>
using namespace std; typedef uint64_t U;
struct T{int p,q;U V;vector<pair<int,int>>M;int g;};
vector<T> t; unordered_map<string,int> idx; unordered_map<U,int> addm;
int mex(U s){return __builtin_ctzll(~s);}
bool has(const vector<pair<int,int>>&M,pair<int,int>x){return binary_search(M.begin(),M.end(),x);}
size_t LIM=400000;
int canon(int p,int q,U V,vector<pair<int,int>> M){
  sort(M.begin(),M.end());M.erase(unique(M.begin(),M.end()),M.end());
  for(auto&e:M)for(auto&f:t[e.second].M)if(f.first==e.first){int s=f.second;const T&S=t[s];
    if(S.p!=p||S.q!=q||S.V!=V)continue; bool ok=true;
    for(auto&x:S.M)if(!has(M,x)){ok=false;break;} if(!ok)continue;
    for(auto&x:M)if(!has(S.M,x)&&!has(t[x.second].M,{x.first,s})){ok=false;break;}
    if(ok)return s;}
  string k((char*)&p,4);k.append((char*)&q,4);k.append((char*)&V,8);for(auto&e:M)k.append((char*)&e,8);
  auto it=idx.find(k);if(it!=idx.end())return it->second;
  U s=V|(1ull<<q);for(auto&e:M){int v=e.first^t[e.second].g;if(v>62)abort();s|=1ull<<v;}
  if(t.size()>LIM){puts(" LIMIT");throw 1;}
  t.push_back({p,q,V,M,mex(s)});return idx[k]=t.size()-1;}
U sx(U V,int c){U r=0;for(int i=0;i<64;i++)if(V>>i&1)r|=1ull<<(i^c);return r;}
int add(int a,int b){ // attach branch b at the root of a
  U k=((U)a<<32)|b;auto it=addm.find(k);if(it!=addm.end())return it->second;
  T A=t[a],B=t[b];vector<pair<int,int>>M;
  for(auto&e:A.M)M.push_back({e.first,add(e.second,b)});
  for(auto&e:B.M)M.push_back({e.first,add(a,e.second)});
  for(int c=0;c<64;c++)if(B.V>>c&1)M.push_back({c,a});
  int r=canon(A.p^B.g,A.q^B.p,sx(A.V,B.g)|(1ull<<(A.p^B.q)),M);
  return addm[k]=r;}
#ifndef NOMAIN
int main(int c,char**v){ // args: N a2 a3 ... ad : sequence n->T(n,a2..ad)
  int N=atoi(v[1]);int leaf=canon(0,0,0,{});int x=leaf;
  try{ for(int i=c-1;i>=2;i--){int y=leaf;for(int j=0;j<atoi(v[i]);j++)y=add(y,x);x=y;}
  printf("branch type %d of %zu:",x,t.size());
  vector<int>s{leaf};for(int n=1;n<=N;n++){s.push_back(add(s.back(),x));printf(" %d",t[s.back()].g);fflush(stdout);
    if(n>=2&&s[n]==s[n-2]){printf("  PROVED periodic from %d, types %zu\n",n-2,t.size());return 0;}}
  printf("  open, types %zu\n",t.size());}catch(int){}
}
#endif
