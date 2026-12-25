// SA for ST-counterexample: path x=0,1..m,y=m+1. lab[i]=0: private T-vertex {x,i}; 1: {i,y}; >=2: group T-vertex.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u; 
int m,sym; int lab[64]; vector<int> g[70]; vector<int> X,Y; long lim,viol,paths; mt19937_64 R;
// v current, vis mask, used groups, len = internal visited + T used
void go(int v,u vis,u used,int len){ if(viol>lim)return;
 // at internal v; moves
 auto fin=[&](int l){paths++; if(l>m)viol+=l-m;};
 for(int d=-1;d<=1;d+=2){int w=v+d; if(w==0)continue; if(w==m+1){fin(len);continue;} if(!(vis>>w&1))go(w,vis|1ull<<w,used,len+1); if(viol>lim)return;}
 if(lab[v]==1)fin(len+1); else if(lab[v]>=2&&!(used>>lab[v]&1)) for(int w:g[lab[v]]) if(!(vis>>w&1)) go(w,vis|1ull<<w,used|1ull<<lab[v],len+2);
}
long cost(long L){lim=L;viol=0;paths=0; for(auto&a:g)a.clear(); for(int i=1;i<=m;i++)if(lab[i]>=2)g[lab[i]].push_back(i);
 for(int i=1;i<m;i++)if(lab[i]>=2&&lab[i]==lab[i+1])return 1e9;
 for(int l=2;l<70;l++)if(g[l].size()==1)return 1e9;
 for(int i=1;i<=m&&viol<=lim;i++)if(lab[i]==0)go(i,1ull<<i,0,2);
 if(viol<=lim)go(1,2,0,1); return viol;}
int main(int c,char**a){m=atoi(a[1]);sym=atoi(a[2]);int nx=atoi(a[3]);R.seed(atoi(a[4]));double tl=atof(a[5]);double T0=atof(a[6]);
 auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();}; long best=1e9; long its=0;
 while(el()<tl){ // init: sym: half h=m/2 , center (m odd)
  int h=m/2; 
  auto mir=[&](int i){return m+1-i;};
  if(sym){ // m odd, centre in a triple; left half: nx singles, rest pairs(orbit pairs)
   // labels handled as involution structure: use partner array on left-half slots with flip bits
  }
  // representation: perm of slots
  // sym: triples {c-d,c,c+d}; singles i->x/y with mirror opposite; pairs {i,j}+mirror, or {i,mir j}+mirror; or {i,mir i}
  vector<int> p(h);iota(p.begin(),p.end(),1);shuffle(p.begin(),p.end(),R); vector<int> fl(h);for(auto&z:fl)z=R()&1;
  vector<int> q(m);iota(q.begin(),q.end(),1);shuffle(q.begin(),q.end(),R);vector<int> kind(m);for(auto&z:kind)z=R()&1;
  auto build=[&]{int L=2; if(sym){int k=0; int d=p[k]; lab[h+1]=L;lab[d]=L;lab[mir(d)]=L;L++;k=1;
     for(int s=0;s<nx;s++,k++){lab[p[k]]=fl[k];lab[mir(p[k])]=!fl[k];}
     while(k<h){ if(k==h-1){lab[p[k]]=lab[mir(p[k])]=L++;k++;} else {int i=p[k],j=p[k+1]; if(fl[k])j=mir(j); lab[i]=lab[j]=L++;lab[mir(i)]=lab[mir(j)]=L++;k+=2;} }
   } else {int k=0; for(;k<nx;k++)lab[q[k]]=kind[k]; int rem=m-nx; if(rem&1){for(int s=0;s<3;s++)lab[q[k++]]=L;L++;} while(k<m){lab[q[k]]=lab[q[k+1]]=L++;k+=2;}} };
  build(); long cur=cost(3000000); double T=T0; long lastimp=its; long lb=cur;
  while(el()<tl&&its-lastimp<6000){its++; auto p2=p,q2=q,f2=fl,k2=kind; int r=1+(R()%4==0);
   while(r--){ if(sym){ if(R()%3)swap(p[R()%h],p[R()%h]); else fl[R()%h]^=1;} else { if(R()%4)swap(q[R()%m],q[R()%m]); else if(nx) kind[R()%nx]^=1; }}
   build(); double uu=(R()%1000000+1)/1e6; long thr=cur*exp(-log(uu)*T)+ (uu<0.1?1:0); if(cur>=1e9)thr=1e9-1; long n=cost(min(thr,20000000L));
   if(n<=thr){cur=n; if(n<lb){lb=n;lastimp=its;} if(n<best){best=n;} if(n==0){printf("FOUND m=%d nx=%d paths=%ld:",m,nx,paths);for(int i=1;i<=m;i++)printf(" %d",lab[i]);puts("");fflush(stdout);return 0;}}
   else {p=p2;q=q2;fl=f2;kind=k2;}
  }}
 printf("m=%d sym=%d nx=%d best=%ld its=%ld\n",m,sym,nx,best,its);}
