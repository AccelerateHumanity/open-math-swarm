// relative-rank online game. State: solved sigma of length 2k-1 (odd values at odd positions). Adversary: rank c in 1..k+1 of the new last odd.
// We append (e,c); the even E in the split row gap goes to one side of c, e to the other.
#include <bits/stdc++.h>
using namespace std; int M; long long nodes=0;
bool lastbad(const vector<int>&s,int k){int c=s[k];int H=1e9,Hp=-1,L=-1,Lp=-1;for(int i=k-1;i>=0;i--){int x=s[i];if(x<c){if(L<x){if(L>=0&&Hp>=0&&Lp<Hp)return true;L=x;Lp=i;}}else if(x<H){H=x;Hp=i;}}return false;}
// extension: c = new odd rank; side 0: e=c-1 (E above), side 1: e=c+1 (E below)
bool extend(const vector<int>&s,int c,int side,vector<int>&t){int k=(s.size()+1)/2;int C=2*c-1;if(c==1&&side==0)return false;if(c==k+1&&side==1)return false;
  int E=2*(c-1);// old even row between old odds c-1 and c, value 2(c-1), exists if 1<c<k+1
  t.clear();for(int x:s){if(x<E)t.push_back(x);else if(x>E)t.push_back(x+2);else t.push_back(side==0?C+1:C-1);}
  t.push_back(side==0?C-1:C+1);if(lastbad(t,t.size()-1))return false;t.push_back(C);if(lastbad(t,t.size()-1))return false;return true;}
map<vector<int>,bool> memo[20];
bool win(const vector<int>&s,int depth){ // can survive depth more moves
  if(depth==0)return true;nodes++;auto it=memo[depth].find(s);if(it!=memo[depth].end())return it->second;int k=(s.size()+1)/2;bool ok=true;
  for(int c=1;c<=k+1&&ok;c++){bool any=false;for(int sd=0;sd<2&&!any;sd++){vector<int>t;if(extend(s,c,sd,t)&&win(t,depth-1))any=true;}ok=any;}
  if(memo[depth].size()<3000000)memo[depth][s]=ok;return ok;}
int main(int a,char**v){int d=atoi(v[1]);for(int i=1;i<=d;i++){nodes=0;for(auto&x:memo)x.clear();bool w=win({1},i);printf("final m=%d relative online win=%d nodes=%lld\n",i+1,w,nodes);fflush(stdout);if(!w)break;}}
