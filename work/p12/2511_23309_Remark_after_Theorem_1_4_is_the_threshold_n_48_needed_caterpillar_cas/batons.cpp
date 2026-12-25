// Independent check of Sections 4 and 8.1 of arXiv:2511.23309 (short maximal batons are determined by the deck).
// e_i=d_i-2, list with sum S and at least 4 positive parts; K=floor((S-1)/2): j-batons with excess p+q<=K fit in cards
// for all j<=(r-1)/2 and all n. Searches for a nonzero difference D(a,b) of two multisets of maximal j-baton types
// (both have exactly r-j members, so the differences sum to 0) that is invisible in the counts of all batons with p+q<=K. usage: batons Smax
#include <bits/stdc++.h>
using namespace std; typedef long long ll; ll Cc[80][80];
int S,K; vector<int> L; vector<int> vals; map<int,int> mult; vector<array<int,2>> Ty; vector<int> D; map<int,int> pos,neg; bool found; vector<int> wit; ll nodes;
int mx(int a,int b){ if(!mult.count(a)||!mult.count(b))return 0; if(a==b)return max(0,mult[a]-1); int u=mult[a],v=mult[b]; return min(min(2*u,2*v),u+v-1);}
ll cnt(int A,int B,int p,int q){ ll r=Cc[A+1][p+1]*Cc[B+1][q+1]; if(p!=q) r+=Cc[A+1][q+1]*Cc[B+1][p+1]; return r;}
void go(size_t k,bool nz){ if(found)return; nodes++; if(k==Ty.size()){ ll s=0; for(int d:D)s+=d; if(nz&&s==0){found=true;wit=D;} return;} int a=Ty[k][0],b=Ty[k][1]; int M=mx(a,b);
  auto tryv=[&](ll d){ if(llabs(d)>M)return; if(d){ auto&mp=d>0?pos:neg; int x=llabs(d); mp[a]+=x; mp[b]+=x; if(mp[a]<=2*mult[a]&&mp[b]<=2*mult[b]){D[k]=d;go(k+1,true);} mp[a]-=x;mp[b]-=x; D[k]=0;} else {D[k]=0;go(k+1,nz);} };
  if(a+b>K){ if(M==0){D[k]=0;go(k+1,nz);return;} for(int d=(nz?-M:0);d<=M;d++)tryv(d);} // first nonzero positive wlog
  else { ll f=0; for(size_t i=0;i<k;i++)if(D[i]) f+=D[i]*cnt(Ty[i][0],Ty[i][1],a,b); if(a==b){} tryv(-f);} }
int main(int c,char**v){ int SM=atoi(v[1]); for(int i=0;i<80;i++){Cc[i][0]=1;for(int j=1;j<80;j++)Cc[i][j]=i?Cc[i-1][j-1]+Cc[i-1][j]:0;}
 ll lists=0,bad=0; for(S=4;S<=SM;S++){ K=(S-1)/2; vector<int> p; function<void(int,int)> gen=[&](int left,int mxp){ if(left==0){ if(p.size()<4)return; int mode=p[0]==p[1]?4:8; 
      if(mode==8&&2*p[1]>S-5+0){ /* e2>=S/2-2 : Lemma 8.3 */ } vector<int> q=p; if(mode==8)q.erase(q.begin());
      L=q; mult.clear(); for(int x:q)mult[x]++; mult[0]=1000; Ty.clear(); int E=q[0]; for(int a=E;a>=0;a--)for(int b=a;b>=0;b--)Ty.push_back({a,b}); sort(Ty.begin(),Ty.end(),[](auto&x,auto&y){return make_tuple(-(x[0]+x[1]),-x[0])<make_tuple(-(y[0]+y[1]),-y[0]);});
      D.assign(Ty.size(),0);pos.clear();neg.clear();found=false;lists++; go(0,false); if(found){bad++; printf("S=%d K=%d mode%d e=",S,K,mode);for(int x:p)printf("%d ",x);printf(" D:");for(size_t i=0;i<Ty.size();i++)if(wit[i])printf(" (%d,%d):%+d",Ty[i][0],Ty[i][1],wit[i]);puts("");}
      return;} for(int x=min(left,mxp);x>=1;x--){p.push_back(x);gen(left-x,x);p.pop_back();} }; gen(S,S); }
 printf("S<=%d lists=%lld flagged=%lld nodes=%lld\n",SM,lists,bad,nodes);}
