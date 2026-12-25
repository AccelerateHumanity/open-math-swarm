#include "tours.h"
int main(int c,char**a){initS();auto L=readB(a[1]);int mr=atoi(a[2]),ms=atoi(a[3]);map<string,map<pair<int,int>,int>>F;
 for(auto&x:L){if(x.r>mr||x.n+x.r>ms)continue;pair<int,int>k{x.n,x.r};F["all"][k]++;int R1=0,C1=0,R2=0,C2=0;
  vector<unsigned>cb(x.r,0);for(int i=0;i<x.n;i++)for(int j=0;j<x.r;j++)if(x.b[i]>>j&1)cb[j]|=1u<<i;
  vector<array<int,2>>rp;for(int i=0;i<x.n;i++)for(int j=0;j<i;j++){int d=__builtin_popcount(x.b[i]^x.b[j]);d=min(d,x.r-d);if(d==1){R1++;rp.push_back({i,j});}if(d==2)R2++;}
  for(int i=0;i<x.r;i++)for(int j=0;j<i;j++){int d=__builtin_popcount(cb[i]^cb[j]);d=min(d,x.n-d);if(d==1)C1++;if(d==2)C2++;}
  if(!R1&&!C1)F["noDeltaY"][k]++;if(!R1)F["noRow1"][k]++;if(!C1)F["noCol1"][k]++;if(!R2&&!R1)F["noRow12"][k]++;if(!C2&&!C1)F["noCol12"][k]++;
  if(c>4){Tours t;if(!t.init(x)){F["INITBAD"][k]++;continue;}int miss=0,missp=0;for(auto q:x.b){bool f=false;t.from(q,[&](const vector<unsigned>&p){f=true;return false;});if(!f)miss++;}
   for(auto p:rp){unsigned u=x.b[p[0]],v=x.b[p[1]];bool f=false;t.from(u,[&](const vector<unsigned>&q){if(t.nrm(q[1])==t.nrm(v)||t.nrm(q.back())==t.nrm(v)){f=true;return false;}return true;});if(!f)missp++;}
   if(miss)F["rowNotInTour"][k]++;if(missp)F["pairNotInTour"][k]++;if(miss==x.n)F["noTourThroughAnyRow"][k]++;
   int all=0;for(auto&g:t.good){t.from(g.first,[&](const vector<unsigned>&p){all=1;return false;});if(all)break;}if(!all)F["NOTOUR"][k]++;}
 }
 for(auto&f:F){printf("%s:",f.first.c_str());for(auto&p:f.second)printf(" (%d,%d):%d",p.first.first,p.first.second,p.second);puts("");}}
