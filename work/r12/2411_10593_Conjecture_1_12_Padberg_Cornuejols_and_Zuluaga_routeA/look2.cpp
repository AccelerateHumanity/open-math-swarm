#include "bb.h"
int main(int c,char**v){int k=atoi(v[1]);vector<Mat> cur={{0}};
 for(int r=2;cur.size();r++){std::set<vector<unsigned long>> seen;vector<Mat> nx,mx;
  for(auto&B:cur){Minors m;m.init(k);int o[16];for(int b:B){srow(b,k,o);m.add(o,false);}bool e=false;
   for(int b=0;b<(1<<(k-1));b++){if(find(B.begin(),B.end(),b)!=B.end())continue;srow(b,k,o);if(!m.add(o,false))continue;e=true;m.pop();Mat N=B;N.push_back(b);if(seen.insert(canon(N,k)).second)nx.push_back(N);}
   if(!e)mx.push_back(B);}
  Cyc C;for(auto&B:mx){int R=B.size();Mat T(k,0);for(int i=0;i<R;i++)for(int j=0;j<k;j++)if(B[i]>>j&1)T[j]|=1<<i;
   int dup=0;map<int,int> dh;for(int i=0;i<k;i++)for(int j=0;j<i;j++){int d=__builtin_popcount(T[i]^T[j]);d=min(d,R-d);dh[d]++;}
   long q=C.run(T,R,500000);int best=999;pair<vector<int>,vector<int>> bs;map<int,int> h;
   for(auto&s:C.sols){int z=0;for(int i=0;i<k;i++){int a=s.first[i],b=s.first[(i+1)%k],e=s.second[i]*(i+1<k?s.second[i+1]:-s.second[0]);int d=__builtin_popcount(T[a]^T[b]);z+=e>0?d:R-d;}h[z]++;if(z<best){best=z;bs=s;}}
   printf("== k=%d cols=%d holes %ld row-dist",k,R,q);for(auto&p:dh)printf(" %d:%d",p.first,p.second);printf("\n  L by columns:");
   vector<string> cs(R,string(k,'.'));for(int i=0;i<k;i++){int a=bs.first[i],b=bs.first[(i+1)%k],sb=i+1<k?bs.second[i+1]:-bs.second[0];for(int j=0;j<R;j++){int x=(bs.second[i]*((T[a]>>j&1)?-1:1)-sb*((T[b]>>j&1)?-1:1))/2;cs[j][i]="-.+"[x+1];}}
   sort(cs.begin(),cs.end(),[](const string&a,const string&b){int x=count(a.begin(),a.end(),'.'),y=count(b.begin(),b.end(),'.');return x!=y?x>y:a<b;});for(auto&s:cs)printf(" %s",s.c_str());puts("");}
  cur=nx;}}
