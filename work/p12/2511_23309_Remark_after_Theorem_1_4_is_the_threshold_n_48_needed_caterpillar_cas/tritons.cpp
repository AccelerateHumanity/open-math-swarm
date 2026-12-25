// Independent check of Section 5 and Theorem 6.5 of arXiv:2511.23309: maximal tritons of length <=(r-4)/2 are determined.
// type (a,b,c): excesses of the two end key vertices and the middle one b. Fits in a card if p+q+s<=K=floor(S/2)+1.
// Lists with e1=e4 (mode 5), and e1=e3>e4>0 (mode 6; triples inside W_{t-1} are known there). usage: tritons Smax
#include <bits/stdc++.h>
using namespace std; typedef long long ll; ll Cc[80][80];
int S,K; map<int,int> mult; vector<array<int,3>> Ty; vector<int> D,Mx; bool found; vector<int> wit; ll nodes; int E; int sym; int kn; // values >kn : positions known
map<int,int> use[2][3];
void go(size_t k,bool nz){ if(found)return; nodes++; if(nodes>400000000){return;} if(k==Ty.size()){ if(nz){found=true;wit=D;}return;} auto t=Ty[k]; int M=Mx[k];
  auto tryv=[&](ll d){ if(llabs(d)>M)return; if(!d){D[k]=0;go(k+1,nz);return;} int g=d>0?0:1,x=llabs(d); bool ok=true;
     if(!sym){ for(int z=0;z<3;z++){use[g][z][t[z]]+=x; if(use[g][z][t[z]]>2*mult[t[z]])ok=false;} }
     else { use[g][0][t[0]]+=x;use[g][0][t[2]]+=x;use[g][1][t[1]]+=x; if(use[g][0][t[0]]>2*mult[t[0]]||use[g][0][t[2]]>2*mult[t[2]]||use[g][1][t[1]]>mult[t[1]])ok=false; }
     if(ok){D[k]=d;go(k+1,true);D[k]=0;}
     if(!sym){for(int z=0;z<3;z++)use[g][z][t[z]]-=x;} else {use[g][0][t[0]]-=x;use[g][0][t[2]]-=x;use[g][1][t[1]]-=x;} };
  if(t[0]+t[1]+t[2]>K){ for(int d=(nz?-M:0);d<=M;d++)tryv(d);} else { ll f=0; for(size_t i=0;i<k;i++)if(D[i]){auto&u=Ty[i]; if(u[1]<t[1])continue; ll c=Cc[u[0]+1][t[0]+1]*Cc[u[2]+1][t[2]+1]; if(sym&&t[0]!=t[2])c+=Cc[u[0]+1][t[2]+1]*Cc[u[2]+1][t[0]+1]; f+=D[i]*c*Cc[u[1]][t[1]];} tryv(-f);} }
int main(int c,char**v){ int SM=atoi(v[1]); for(int i=0;i<80;i++){Cc[i][0]=1;for(int j=1;j<80;j++)Cc[i][j]=i?Cc[i-1][j-1]+Cc[i-1][j]:0;}
 ll lists=0,bad=0; for(S=4;S<=SM;S++){ K=S/2+1; vector<int> p; function<void(int,int)> gen=[&](int left,int mxp){ if(left==0){ if(p.size()<4)return; int mode=p[0]==p[3]?5:(p[0]==p[2]?6:0); if(!mode)return;
   mult.clear(); for(int x:p)mult[x]++; mult[0]=1000; E=p[0]; kn=E; if(mode==5)kn=99; else { size_t t=4; while(t<p.size()&&p[t-1]!=p[t])t++; if(t>=p.size())return; /* all branch positions known */ kn=p[t-1]; }
   for(sym=0;sym<2;sym++){ Ty.clear(); for(int a=0;a<=E;a++)for(int b=0;b<=E;b++)for(int d=0;d<=E;d++){ if(sym&&d>a)continue; if(!mult.count(a)||!mult.count(b)||!mult.count(d)) {} Ty.push_back({a,b,d}); }
     sort(Ty.begin(),Ty.end(),[](auto&x,auto&y){return x[0]+x[1]+x[2]>y[0]+y[1]+y[2];});
     Mx.assign(Ty.size(),0); for(size_t i=0;i<Ty.size();i++){auto t=Ty[i]; if(!mult.count(t[0])||!mult.count(t[1])||!mult.count(t[2]))continue; if(t[0]>kn&&t[1]>kn&&t[2]>kn)continue; map<int,int>u; for(int z=0;z<3;z++)u[t[z]]++; bool ok=true; for(auto&w:u)if(mult[w.first]<w.second)ok=false; if(!ok)continue; int M=min(min(2*mult[t[0]],2*mult[t[1]]),2*mult[t[2]]); Mx[i]=M; }
     D.assign(Ty.size(),0); for(auto&x:use)for(auto&y:x)y.clear(); found=false; nodes=0; lists++; go(0,false);
     if(nodes>400000000)printf("LIMIT "); if(found||nodes>400000000){bad++; printf("S=%d K=%d mode%d sym%d e=",S,K,mode,sym);for(int x:p)printf("%d ",x);printf(" D:");if(found)for(size_t i=0;i<Ty.size();i++)if(wit[i])printf(" (%d,%d,%d):%+d",Ty[i][0],Ty[i][1],Ty[i][2],wit[i]);puts("");fflush(stdout);} }
   return;} for(int x=min(left,mxp);x>=1;x--){p.push_back(x);gen(left-x,x);p.pop_back();} }; gen(S,S); }
 printf("S<=%d cases=%lld flagged=%lld\n",SM,lists,bad);}
