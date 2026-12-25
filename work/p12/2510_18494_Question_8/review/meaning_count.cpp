// Independent count of irreducible FAT colorings from Definitions 2.1, 5.2, 5.4 of arXiv:2510.18494.
// Enumerates set partitions (restricted growth strings) with at most K classes; exact integer arithmetic.
#include <cstdio>
#include <vector>
#include <string>
#include <set>
using namespace std;
typedef vector<int> P;
int N,K; vector<vector<int>> A; vector<P> fat; P c;
void test(int k){
  // alpha = an/ad, read off from any vertex and any class not containing it; alpha=0 if k=1
  long an=0,ad=1; bool have=(k==1);
  static int cnt[64];
  for(int v=0;v<N;v++){
    for(int i=0;i<k;i++)cnt[i]=0;
    for(int w:A[v])cnt[c[w]]++;
    long dg=A[v].size();
    for(int i=0;i<k;i++)if(i!=c[v]){
      if(dg==0)continue;               // 0 = alpha*0 holds for every alpha
      if(!have){an=cnt[i];ad=dg;have=true;}
      if(cnt[i]*ad!=an*dg)return;
    }
    if(have && cnt[c[v]]*ad!=(ad-(k-1)*an)*dg)return;
  }
  fat.push_back(c);
}
void rec(int i,int k){ if(i==N){test(k);return;}
  for(int x=0;x<=k&&x<K;x++){c[i]=x;rec(i+1,x==k?k+1:k);} }
bool finer(const P&a,const P&b){ // every class of b is a union of classes of a
  for(int i=0;i<N;i++)for(int j=0;j<i;j++)if(a[i]==a[j]&&b[i]!=b[j])return false; return true;}
void run(const char*s,int n,vector<pair<int,int>>E,int kmax){
  N=n;K=kmax;A.assign(n,{});for(auto e:E){A[e.first].push_back(e.second);A[e.second].push_back(e.first);}
  vector<int>st{0};set<int>seen{0};while(st.size()){int v=st.back();st.pop_back();for(int w:A[v])if(seen.insert(w).second)st.push_back(w);}
  fat.clear();c.assign(n,0);rec(0,0);
  int irr=0;for(auto&x:fat){bool ok=true;for(auto&y:fat)if(y!=x&&finer(y,x))ok=false;irr+=ok;}
  printf("%s: vertices=%d connected=%d maxclasses=%d FAT=%zu irreducible=%d\n",s,n,(int)seen.size()==n,kmax,fat.size(),irr);fflush(stdout);
}
int main(){
  run("K2",2,{{0,1}},2);
  run("C6",6,{{0,1},{1,2},{2,3},{3,4},{4,5},{5,0}},6);
  for(int b=3;b<=5;b++){int n=b-2;vector<pair<int,int>>E; // c=0,d=1,y=2..n+3
    for(int i=0;i<n+2;i++){E.push_back({0,2+i});E.push_back({1,2+i});}
    for(int j=0;j<n;j++){int u=n+4+4*j;E.push_back({0,u});E.push_back({u,u+1});E.push_back({u+1,1});
      E.push_back({0,u+2});E.push_back({0,u+3});E.push_back({u+2,u+3});}
    int V=5*n+4; run(("G_"+to_string(b)).c_str(),V,E,V<=14?V:3);} // k<=delta+1=3 (Prop. 2.8) for b=5
  for(int s=3;s<=6;s++){vector<pair<int,int>>E;for(int i=1;i<s;i++)for(int j=1;j<i;j++)E.push_back({i,j});
    run(("K_"+to_string(s-1)+"+K_1 (Shaebani)").c_str(),s,E,s);}
}
