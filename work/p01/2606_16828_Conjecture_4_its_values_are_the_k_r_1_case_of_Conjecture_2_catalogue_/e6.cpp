#include "crimw.h"
// learn DFA of one regular feature; check exactness on all words<=M
int main(int c,char**v){int N=atoi(v[1]),M=atoi(v[2]); build(N);
 auto lab=[&](u w,int mode)->int{ w=trim(w); int g=T[w]; int o=len(w)%2; if(mode==0) return g==0; if(mode==1) return o?2:g==1; if(mode==2) return o?g==2:2; return o?(g==2?4:5):min(g,3);};
 for(int mode=0;mode<4;mode++) for(int b=4;b<=12;b++){ map<vector<char>,int> id; vector<u> rep; vector<array<int,2>> d; bool ov=false;
  auto row=[&](u p){vector<char> r; for(int l=0;l<=b;l++) for(u s=0;s<(1ULL<<l);s++) r.push_back(lab((p<<l)|s,mode)); return r;};
  id[row(1)]=0; rep.push_back(1);
  for(size_t i=0;i<rep.size();i++){array<int,2> t; for(int x=0;x<2;x++){u p=rep[i]<<1|x; if(len(p)+b>N){ov=true;t[x]=i;continue;} auto r=row(p); auto it=id.find(r); if(it==id.end()){it=id.emplace(r,(int)rep.size()).first;rep.push_back(p);} t[x]=it->second;} d.push_back(t);}
  long bad=0; u ex=0; vector<uint16_t> st(2ULL<<M); st[1]=0; vector<char> out; for(u r:rep) out.push_back(lab(r,mode)); for(u w=2;w<(2ULL<<M);w++){st[w]=d[st[w>>1]][w&1]; if(lab(w,mode)!=out[st[w]]){ if(!bad++) ex=w;}}
  printf("mode%d b=%d states=%zu ov=%d maxrep=%d bad=%ld %s\n",mode,b,rep.size(),ov,len(rep.back()),bad,ex?str(ex).c_str():""); fflush(stdout); if(!bad&&!ov) break; } }
