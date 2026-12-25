// For each input domain and element v: replace v by m clones with uniform laws; list connected maximal results with small gap.
#include "common.h"
int main(int c,char**A){int slack=atoi(A[1]);int m=atoi(A[2]);double T=atof(A[3]);size_t keep=atoi(A[4]);string l;set<Dom> out;auto t0=clock();vector<Dom> in;while(getline(cin,l)){Dom D=rd(l);if(D.size())in.push_back(D);}
 long tried=0;int done=0;
 for(auto&D:in){int n=D[0].size(),n2=n+m-1,N=n2*(n2-1)/2; if((clock()-t0)/(double)CLOCKS_PER_SEC>T)break;done++;
  // clones of v: labels v, n, n+1, ...; clone order index 0..m-1
  for(int v=0;v<n;v++){ long tot=1;for(int i=0;i<n-1;i++)tot*=6; V oth;for(int i=0;i<n;i++)if(i!=v)oth.push_back(i);
   // base laws
   auto orig=[&](int x){return x<n?x:v;}; auto idx=[&](int x){return x<n?0:x-n+1;};
   Laws B(n2);for(int a=0;a<n2;a++)for(int b=a+1;b<n2;b++)for(int d=b+1;d<n2;d++){int o[3]={orig(a),orig(b),orig(d)};if(o[0]==o[1]||o[1]==o[2]||o[0]==o[2])continue;int e[3]={a,b,d};int s[3]={o[0],o[1],o[2]};sort(s,s+3);int L=lawOf(D,s[0],s[1],s[2]);int x=s[L/2];for(int k=0;k<3;k++)if(o[k]==x)B.add(a,b,d,2*k+(L&1));}
   // per x prefilter: allowed laws for (v_i,v_j,x) with at least all of D liftable: skip, just enumerate recursively with cap test
   vector<int> code(n-1); long step=1;
   mt19937 g(1); if(tot>50000){step=tot;}
   for(long z=0;z<(step==1?tot:60000);z++){long y=z; for(int i=0;i<n-1;i++){if(step==1){code[i]=y%6;y/=6;}else code[i]=g()%6;}
    for(int q=0;q<(m>2?6:1);q++){ if((clock()-t0)/(double)CLOCKS_PER_SEC>T)break; Laws L=B;
     auto addl=[&](int a,int b,int d,int which,int nb){int e[3]={a,b,d};int s[3]={a,b,d};sort(s,s+3);int k=0;while(s[k]!=e[which])k++;L.add(s[0],s[1],s[2],2*k+nb);};
     V cl={v};for(int i=0;i<m-1;i++)cl.push_back(n+i);
     for(int i=0;i<m;i++)for(int j=i+1;j<m;j++){for(int o=0;o<n-1;o++)addl(cl[i],cl[j],oth[o],code[o]/2,code[o]&1);for(int k=j+1;k<m;k++)addl(cl[i],cl[j],cl[k],q/2,q&1);}
     tried++; Enum E(L,N+1+slack,20000); if(E.over||(int)E.D.size()<n2)continue;
     int f=fixedp(E.D); if((int)E.D.size()<N+1-f)continue; // quick
     Maxl M(E.D); if(!M.condorcet()||!M.maximal())continue; if(out.size()<200000)out.insert(canon(E.D)); }}
  }}
 vector<pair<pair<int,int>,const Dom*>> k;map<pair<int,int>,int>h;for(auto&D:out){int n=D[0].size();int gp=(int)D.size()-n*(n-1)/2-1,f=fixedp(D);k.push_back({{gp,-f},&D});h[{gp,f}]++;}
 sort(k.begin(),k.end());fprintf(stderr,"inputs %d/%zu tried %ld found %zu:",done,in.size(),tried,out.size());int z=0;for(auto&x:h)if(z++<24)fprintf(stderr," (%d,%d):%d",x.first.first,x.first.second,x.second);fprintf(stderr,"\n");
 for(size_t i=0;i<k.size()&&i<keep;i++)pr(*k[i].second);}
