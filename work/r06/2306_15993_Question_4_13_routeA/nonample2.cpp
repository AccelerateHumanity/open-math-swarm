// Search for a peak-pit domain that is maximal but has a pair (0,1) always ordered 0 above 1.
// Greedy random completion among orders with 0 above 1; then look for a compatible order with 1 above 0.
#include <bits/stdc++.h>
using namespace std; typedef mt19937_64 R; R rng;
int n; int top_[12][12][12],bot_[12][12][12]; // indexed by sorted triple -> element masks
void s3(int&a,int&b,int&c){if(a>b)swap(a,b);if(b>c)swap(b,c);if(a>b)swap(a,b);}
bool full(int t,int b){return __builtin_popcount(t)==3&&__builtin_popcount(b)==3;}
int seq[12],pos_; int mode; // 0: need 0>1, 1: need 1>0
bool needNew; vector<int> found; long nodes;
bool okplace(int v,int used,bool&chg){ // v is placed after seq[0..pos_-1]
  for(int i=0;i<pos_;i++)for(int w=0;w<n;w++)if(w!=v&&!(used>>w&1)){
    int a=seq[i],b=v,c=w;s3(a,b,c);int t=top_[a][b][c]|1<<seq[i],o=bot_[a][b][c]|1<<w;
    if(full(t,o))return false; if(t!=top_[a][b][c]||o!=bot_[a][b][c])chg=true;}
  return true;}
bool dfs(int used,bool chg){
  nodes++; if(pos_==n){if(needNew&&!chg)return false;found.assign(seq,seq+n);return true;}
  int c[12],m=0;for(int v=0;v<n;v++)if(!(used>>v&1)){ if(mode==0&&v==1&&!(used&1))continue; if(mode==1&&v==0&&!(used&2))continue; c[m++]=v;}
  shuffle(c,c+m,rng);
  for(int i=0;i<m;i++){bool g=chg; if(!okplace(c[i],used,g))continue; seq[pos_++]=c[i]; bool r=dfs(used|1<<c[i],g); pos_--; if(r)return true;}
  return false;}
void add(const vector<int>&p){for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++){int a=p[i],b=p[j],c=p[k];s3(a,b,c);top_[a][b][c]|=1<<p[i];bot_[a][b][c]|=1<<p[k];}}
long cnt; void count(int used){ if(pos_==n){cnt++;return;} for(int v=0;v<n;v++)if(!(used>>v&1)){bool g=false; if(!okplace(v,used,g))continue; seq[pos_++]=v;count(used|1<<v);pos_--;}}
int main(int c,char**v){n=atoi(v[1]);double T=atof(v[2]);rng.seed(atoi(v[3]));auto t0=chrono::steady_clock::now();
 long runs=0,bad=0,best=1e9;map<long,long>hist;
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<T){runs++;
  memset(top_,0,sizeof top_);memset(bot_,0,sizeof bot_);
  vector<vector<int>>D; int style=rng()%3;
  if(style){ // short random walk seeds
    vector<int>p(n);iota(p.begin(),p.end(),0);shuffle(p.begin(),p.end(),rng);if(find(p.begin(),p.end(),0)>find(p.begin(),p.end(),1)){for(int&x:p)if(x<2)x=1-x;} add(p);D.push_back(p);}
  for(;;){ mode=0;pos_=0;needNew=true; if(!dfs(0,false))break; add(found);D.push_back(found);}
  mode=1;pos_=0;needNew=false; if(!dfs(0,false)){bad++; cnt=0;pos_=0;count(0);hist[cnt]++; if(cnt<best){best=cnt;printf("size %ld ",cnt);printf("NONAMPLE n=%d generators:",n);for(auto&p:D){for(int x:p)printf("%d",x);printf(" ");}puts("");fflush(stdout);}}
 }
 printf("target %d; sizes:",n*(n-1)/2+1);for(auto&h:hist)printf(" %ld:%ld",h.first,h.second);puts("");printf("n=%d runs=%ld bad=%ld\n",n,runs,bad);}
