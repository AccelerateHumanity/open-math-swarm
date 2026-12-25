#include "bb.h"
// column-maximal BB matrices T (k rows, 2(k-1) distinct columns). For rows i,j at signed distance d<=2 (or minimal): can row i be inserted next to j in EVERY hole of T\i ?
int main(int c,char**v){int k=atoi(v[1]),R=2*(k-1);vector<Mat> cur={{0}};
 for(int r=2;r<=R;r++){std::set<vector<unsigned long>> seen;vector<Mat> nx;
  for(auto&B:cur){Minors m;m.init(k);int o[16];for(int b:B){srow(b,k,o);m.add(o,false);}
   for(int b=0;b<(1<<(k-1));b++){if(find(B.begin(),B.end(),b)!=B.end())continue;srow(b,k,o);if(!m.add(o,false))continue;m.pop();Mat N=B;N.push_back(b);if(seen.insert(canon(N,k)).second)nx.push_back(N);}}
  cur=nx;fprintf(stderr,"r=%d %zu\n",r,cur.size());}
 // even larger?
 map<int,array<long,4>> st; map<string,int> prof; long noAny=0,noPairAll=0;
 for(auto&B:cur){Mat T(k,0);for(int i=0;i<R;i++)for(int j=0;j<k;j++)if(B[i]>>j&1)T[j]|=1<<i;
  string pf;bool good=false;map<int,int> dh;
  for(int i=0;i<k;i++)for(int j=0;j<k;j++)if(i!=j){int d=__builtin_popcount(T[i]^T[j]);bool neg=d>R-d;d=min(d,R-d);if(i<j)dh[d]++;if(d>3)continue;
    Mat S;for(int q=0;q<k;q++)if(q!=i)S.push_back(T[q]);int jj=j-(j>i);Cyc C;C.run(S,R,100000000);long f=0,both=0;
    for(auto&s:C.sols){int pos=find(s.first.begin(),s.first.end(),jj)-s.first.begin();int ok=0;for(int side=0;side<2;side++){
        vector<int> p,sg;for(int q=0;q<k-1;q++){if(q==pos&&!side){p.push_back(k-1);sg.push_back(neg?-s.second[q]:s.second[q]);}p.push_back(s.first[q]);sg.push_back(s.second[q]);if(q==pos&&side){p.push_back(k-1);sg.push_back(neg?-s.second[q]:s.second[q]);}}
        Mat U=S;U.push_back(T[i]);
        // both signs are the same pair up to L sign; antiperiodic closure uses s[0]
        ok+=check(U,R,p,sg);}
      if(!ok)f++;if(ok==2)both++;}
    auto&a=st[d];a[0]++;a[1]+=f>0;a[2]+=C.sols.size();a[3]+=f;if(!f)good=true;}
  if(!good)noPairAll++;
  for(auto&p:dh)pf+=" "+to_string(p.first)+":"+to_string(p.second);prof[pf]++;}
 printf("k=%d maximal %zu ; no pair with all holes extendable: %ld\n",k,cur.size(),noPairAll);
 for(auto&s:st)printf(" dist %d: pairs %ld, with failure %ld; holes %ld failing %ld\n",s.first,s.second[0],s.second[1],s.second[2],s.second[3]);
 for(auto&p:prof)printf("  distance profile%s  x%d\n",p.first.c_str(),p.second);}
