// random connected growth from identity by adjacent swaps; test ampleness, record size
#include <bits/stdc++.h>
using namespace std; typedef vector<int> P; int n;
int main(int c,char**v){n=atoi(v[1]);int T=atoi(v[2]);mt19937 g(atoi(v[3]));
 map<int,int> sizes; long nonample=0;
 for(int t=0;t<T;t++){
  // seen[tri][x][pos]
  vector<array<int,3>> cnt(n*n*n); // key sorted triple*, bitmask of positions per element
  auto id=[&](int a,int b,int c){return (a*n+b)*n+c;};
  auto ins=[&](const P&p,bool commit){ for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++){
     int e[3]={p[i],p[j],p[k]};int s[3]={e[0],e[1],e[2]};sort(s,s+3);auto&A=cnt[id(s[0],s[1],s[2])];
     int m[3]; bool ok=false; for(int q=0;q<3;q++){int pos=e[0]==s[q]?0:e[1]==s[q]?1:2;m[q]=A[q]|(1<<pos);if(m[q]!=7)ok=true;}
     if(!commit&&!ok)return false; if(commit)for(int q=0;q<3;q++)A[q]=m[q];} return true;};
  P id0(n);iota(id0.begin(),id0.end(),0);set<P>D{id0};vector<P>F;ins(id0,true);
  auto push=[&](P p){for(int i=0;i+1<n;i++){swap(p[i],p[i+1]);if(!D.count(p))F.push_back(p);swap(p[i],p[i+1]);}};push(id0);
  int mode=t%3;
  while(!F.empty()){int i= mode==0? g()%F.size(): mode==1? F.size()-1-g()%min<size_t>(F.size(),n): g()%min<size_t>(F.size(),3);P p=F[i];F[i]=F.back();F.pop_back();if(D.count(p)||!ins(p,false))continue;ins(p,true);D.insert(p);push(p);}
  vector<char> inv(n*n);for(auto&p:D)for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)inv[p[i]*n+p[j]]=1;
  int am=1;for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j&&!inv[i*n+j])am=0;
  if(!am){if(nonample++<3){printf("NONAMPLE size %zu\n",D.size());for(auto&p:D){for(int x:p)printf("%d",x);printf(" ");}puts("");}}
  sizes[D.size()]++;}
 printf("n=%d nonample %ld; smallest sizes:",n,nonample);int q=0;for(auto&s:sizes)if(q++<6)printf(" %d:%d",s.first,s.second);puts("");}
