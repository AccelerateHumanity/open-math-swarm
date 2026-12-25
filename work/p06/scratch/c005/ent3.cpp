// For each binary y of length n, compute S(y)=sum_x e log e for 3-deletion (mode D: x supersequences, length n+3)
// or 3-insertion (mode I: x subsequences of length n-3). Entropy maximizers = minimizers of S.
#include <bits/stdc++.h>
using namespace std;
int main(int argc,char**argv){
  char mode=argv[1][0]; int n=atoi(argv[2]); int k=3;
  vector<double> lg(100000); for(int i=1;i<100000;i++) lg[i]=i*log((double)i);
  vector<uint64_t> buf; buf.reserve(1<<20);
  vector<pair<double,uint32_t>> res;
  for(uint32_t y=0;y<(1u<<n);y++){
    // symmetry: only y with bit n-1 ==0 (complement); reversal skip later
    if((y>>(n-1))&1) continue;
    uint32_t r=0; for(int i=0;i<n;i++) if((y>>i)&1) r|=1u<<(n-1-i);
    uint32_t rc=(~r)&((1u<<n)-1); uint32_t rep=min(r,rc); if(rep<y) continue;
    buf.clear();
    if(mode=='I'){
      int m=n-k;
      for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int c=b+1;c<n;c++){
        uint64_t x=0;int p=0; for(int i=0;i<n;i++){ if(i==a||i==b||i==c) continue; x|=(uint64_t)((y>>i)&1)<<p; p++; }
        buf.push_back(x);
      }
    } else {
      int L=n+k;
      for(int a=0;a<L;a++)for(int b=a+1;b<L;b++)for(int c=b+1;c<L;c++)for(int bits=0;bits<8;bits++){
        uint64_t x=0;int p=0,t=0; for(int i=0;i<L;i++){ uint64_t v; if(i==a||i==b||i==c){v=(bits>>t)&1;t++;} else {v=(y>>p)&1;p++;} x|=v<<i; }
        buf.push_back(x);
      }
    }
    sort(buf.begin(),buf.end());
    double S=0; size_t i=0; while(i<buf.size()){ size_t j=i; while(j<buf.size()&&buf[j]==buf[i]) j++; S+=lg[j-i]; i=j; }
    res.push_back({S,y});
  }
  sort(res.begin(),res.end());
  for(int t=0;t<min<size_t>(5,res.size());t++){ printf("%c n=%d S=%.10f y=",mode,n,res[t].first); for(int i=0;i<n;i++) printf("%d",(res[t].second>>i)&1); printf("\n"); }
}
