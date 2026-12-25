#include "bb.h"
// every BB matrix (k rows, r<=R distinct columns), every column pair c,d differing (up to sign) only in row q, every hole:
// replace (c,d;q) by (w;q1,q2): B''=[Z z; y +; y -]. Is the hole with q -> q1,q2 or q2,q1 a hole of B''? Is B'' BB?
int main(int c,char**v){int k=atoi(v[1]),R=atoi(v[2]);vector<Mat> cur={{0}};
 for(int r=2;r<=R&&cur.size();r++){std::set<vector<unsigned long>> seen;vector<Mat> nx;
  for(auto&B:cur){Minors m;m.init(k);int o[16];for(int b:B){srow(b,k,o);m.add(o,false);}
   for(int b=0;b<(1<<(k-1));b++){if(find(B.begin(),B.end(),b)!=B.end())continue;srow(b,k,o);if(!m.add(o,false))continue;m.pop();Mat N=B;N.push_back(b);if(seen.insert(canon(N,k)).second)nx.push_back(N);}}
  cur=nx;long trip=0,notbb=0,holes=0,f0=0,f1=0,f2=0,f0all=0;
  for(auto&B0:cur)for(int a=0;a<r;a++)for(int b=0;b<a;b++){Mat B=B0;int z=B[a]^B[b],F=(1<<k)-1;
     if(__builtin_popcount(z)!=1){B[b]^=F;z=F^z;if(__builtin_popcount(z)!=1)continue;} // resign column b so that a,b differ exactly in row q
     Mat T(k,0);for(int i=0;i<r;i++)for(int j=0;j<k;j++)if(B[i]>>j&1)T[j]|=1<<i;Cyc C;C.run(T,r,1000000);
     int q=__builtin_ctz(z);trip++;
     Mat U;auto del=[&](int x){return (x&((1<<b)-1))|((x>>(b+1))<<b);};for(int t:T)U.push_back(del(t));U.push_back(del(T[q]^(1<<a)));
     if(!inBB(U,r-1))notbb++;long f=0;
     for(auto&s:C.sols){holes++;int pos=find(s.first.begin(),s.first.end(),q)-s.first.begin(),ok=0;
       for(int side=0;side<2;side++){auto p=s.first,g=s.second;p.insert(p.begin()+pos+side,k);g.insert(g.begin()+pos+side,s.second[pos]);ok+=check(U,r-1,p,g);}
       if(ok==0)f0++;else if(ok==1)f1++;else f2++;if(!ok)f++;}
     if(f==(long)C.sols.size())f0all++;}
  printf("k=%d r=%d classes %zu triples %ld (B'' not BB %ld) holes %ld: neither %ld one %ld both %ld ; triples where all holes fail %ld\n",k,r,cur.size(),trip,notbb,holes,f0,f1,f2,f0all);fflush(stdout);}}
