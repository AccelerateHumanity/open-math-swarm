// maximal peak-pit Condorcet domains containing the identity: exhaustive (n<=5) or random (n>=6).
// reports sizes, copiousness and ampleness.
#include <bits/stdc++.h>
using namespace std; typedef vector<int> V;
int n; vector<V> P; vector<array<int,3>> T; vector<vector<unsigned char>> cls; // cls[t][perm]=pattern 0..5
// patterns: 0 abc 1 acb 2 cab 3 cba 4 bca 5 bac (hexagon order)
int pat(int pa,int pb,int pc){ if(pa<pb&&pb<pc)return 0; if(pa<pc&&pc<pb)return 1; if(pc<pa&&pa<pb)return 2; if(pc<pb&&pb<pa)return 3; if(pb<pc&&pc<pa)return 4; return 5;}
int allowed[64]; // is a set of patterns Condorcet
map<int,array<long,4>> st; set<vector<int>> seen; long nm=0;
void check(const V&D){
  int m=T.size(); V S(m,0); for(int t=0;t<m;t++)for(int p:D)S[t]|=1<<cls[t][p];
  vector<char> in(P.size(),0); for(int p:D)in[p]=1;
  for(size_t p=0;p<P.size();p++)if(!in[p]){bool ok=true;for(int t=0;t<m&&ok;t++)ok=allowed[S[t]|1<<cls[t][p]]; if(ok)return;}
  if(!seen.insert(D).second)return;
  nm++; bool cop=true; for(int t=0;t<m;t++)if(__builtin_popcount(S[t])<4)cop=false;
  bool ample=true; for(int a=0;a<n;a++)for(int b=a+1;b<n;b++){bool r=false;for(int p:D){if(P[p][a]>P[p][b]){r=true;break;}} if(!r)ample=false;}
  auto&s=st[D.size()]; s[0]++; if(!cop)s[1]++; if(!ample){s[2]++; if(s[2]==1){printf("NONAMPLE size %zu:",D.size());for(int p:D){V o(n);for(int i=0;i<n;i++)o[P[p][i]]=i+1;printf(" ");for(int x:o)printf("%d",x);}puts("");}}
}
int R4[4]={0b000111,0b100011,0b110001,0b001111}; // windows of 4 consecutive patterns containing 0 set below
void rec(int t,const V&D){ if(t==(int)T.size()){check(D);return;}
  set<V> done; for(int r=0;r<4;r++){V E;for(int p:D)if(R4[r]>>cls[t][p]&1)E.push_back(p); if(done.insert(E).second)rec(t+1,E);} }
int main(int c,char**v){ n=atoi(v[1]); long it=c>2?atol(v[2]):0; mt19937 g(c>3?atoi(v[3]):1);
  for(int r=0;r<4;r++){int m=0;for(int j=0;j<4;j++)m|=1<<((6-r+j)%6);R4[r]=m;}
  for(int m=0;m<64;m++){allowed[m]=0; // never condition: pairs of patterns to be missing
    int miss[9][2]={{0,1},{1,2},{2,3},{3,4},{4,5},{5,0},{0,3},{1,4},{2,5}}; for(auto&q:miss)if(!(m>>q[0]&1)&&!(m>>q[1]&1))allowed[m]=1;}
  V o(n);iota(o.begin(),o.end(),0);do{V q(n);for(int i=0;i<n;i++)q[o[i]]=i;P.push_back(q);}while(next_permutation(o.begin(),o.end()));
  for(int c=0;c<n;c++)for(int b=0;b<c;b++)for(int a=0;a<b;a++)T.push_back({a,b,c});
  for(auto&t:T){vector<unsigned char>x;for(auto&q:P)x.push_back(pat(q[t[0]],q[t[1]],q[t[2]]));cls.push_back(x);}
  V all(P.size());iota(all.begin(),all.end(),0);
  if(!it)rec(0,all); else for(long i=0;i<it;i++){V ord(T.size());iota(ord.begin(),ord.end(),0);shuffle(ord.begin(),ord.end(),g);V D=all;
    int bias=g()%3; for(int t:ord){ int best=-1;V bE; int tr=bias+1; for(int k=0;k<tr;k++){int r=g()%4;V E;for(int p:D)if(R4[r]>>cls[t][p]&1)E.push_back(p); if(best<0||E.size()>bE.size()){best=r;bE=E;}} D=bE;} check(D);}
  printf("n=%d maximal %ld\nsize: count noncopious nonample\n",n,nm); for(auto&s:st)printf("%d: %ld %ld %ld\n",s.first,s.second[0],s.second[1],s.second[2]);
}
