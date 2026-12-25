// explore triangle patterns realizable by N points; every triple (a<b<c) gets 0 = acute, 1/2/3 = obtuse at a/b/c, two bits per triple
// usage: enumr N steps seed
#include <bits/stdc++.h>
using namespace std; typedef long double D; typedef unsigned long long u64;
int N; vector<array<int,3>> T; int idx[8][8][8];
struct P{D x,y;};
mt19937_64 rng; D U(){return (rng()>>1)/(D)(1ull<<63);} D G(){static normal_distribution<double> g;return g(rng);}
vector<vector<int>> tp; vector<vector<array<int,4>>> stp;
int dotsign(P a,P b,P c){ // angle at a; returns 0 if near-degenerate
  D ux=b.x-a.x,uy=b.y-a.y,vx=c.x-a.x,vy=c.y-a.y; D d=ux*vx+uy*vy,n=sqrtl((ux*ux+uy*uy)*(vx*vx+vy*vy)); if(fabsl(d)<1e-9L*n||n==0)return 0; return d>0?1:-1;}
u64 code(const vector<P>&p,bool&ok){u64 m=0;ok=true;for(size_t t=0;t<T.size();t++){auto[a,b,c]=T[t];int s=dotsign(p[a],p[b],p[c]),u=dotsign(p[b],p[a],p[c]),v=dotsign(p[c],p[a],p[b]);if(!s||!u||!v){ok=false;return 0;} u64 st=s<0?1:u<0?2:v<0?3:0;m|=st<<(2*t);}return m;}
unordered_map<u64,u64> memo;
u64 canon(u64 m){auto it=memo.find(m);if(it!=memo.end())return it->second;u64 b=~0ull;for(size_t z=0;z<tp.size();z++){auto&q=tp[z];auto&w=stp[z];u64 r=0;for(size_t t=0;t<T.size();t++)r|=(u64)w[t][m>>(2*t)&3]<<(2*q[t]);b=min(b,r);} if(memo.size()<30000000)memo[m]=b;return b;}
int main(int c,char**v){N=atoi(v[1]);u64 S=atoll(v[2]);rng.seed(atoi(v[3]));
 for(int a=0;a<N;a++)for(int b=a+1;b<N;b++)for(int d=b+1;d<N;d++){int k=T.size();T.push_back({a,b,d});int q[3]={a,b,d};sort(q,q+3);do idx[q[0]][q[1]][q[2]]=k;while(next_permutation(q,q+3));}
 vector<int> p(N);iota(p.begin(),p.end(),0);do{vector<int> q;for(auto&t:T)q.push_back(idx[p[t[0]]][p[t[1]]][p[t[2]]]);tp.push_back(q);vector<array<int,4>> w;for(auto&t:T){array<int,4> z;z[0]=0;for(int j=0;j<3;j++){int r=1;for(int l=0;l<3;l++)if(p[t[l]]<p[t[j]])r++;z[j+1]=r;}w.push_back(z);}stp.push_back(w);}while(next_permutation(p.begin(),p.end()));
 unordered_map<u64,int> id;vector<vector<P>> rep;vector<u64> key;vector<int> cnt;
 vector<P> cur(N);
 auto add=[&](const vector<P>&q){bool ok;u64 m=code(q,ok);if(!ok)return -1;u64 k=canon(m);auto it=id.find(k);if(it==id.end()){id[k]=rep.size();rep.push_back(q);key.push_back(k);cnt.push_back(1);return (int)rep.size()-1;}cnt[it->second]++;if(rng()%4==0)rep[it->second]=q;return it->second;};
 while(rep.empty()){for(auto&q:cur)q={G(),G()};add(cur);}
 u64 last=0;size_t ln=0;
 for(u64 s=0;s<S;s++){int i;{int a=rng()%rep.size(),b=rng()%rep.size();i=cnt[a]<cnt[b]?a:b;}
  auto q=rep[i];int L=1+rng()%4;
  for(int l=0;l<L;l++){int a=rng()%N;int m=rng()%6;int b=rng()%N,d=rng()%N;while(b==a)b=rng()%N;while(d==a||d==b)d=rng()%N;
   P B=q[b],E=q[d];D R=hypotl(B.x-E.x,B.y-E.y);D e=expl(-U()*9);
   if(m==0){q[a]={G(),G()};}
   else if(m==1){D r=hypotl(q[a].x-B.x,q[a].y-B.y);q[a].x+=G()*r*e;q[a].y+=G()*r*e;}
   else if(m==2){q[a]={B.x+G()*R*e,B.y+G()*R*e};}
   else if(m==3){D t=U()*6.283185307179586L,r=R/2*(1+G()*e);q[a]={(B.x+E.x)/2+r*cosl(t),(B.y+E.y)/2+r*sinl(t)};}
   else if(m==4){D t=G()*expl(G()*2);D w=G()*e;q[a]={B.x-(E.y-B.y)*t+(E.x-B.x)*w,B.y+(E.x-B.x)*t+(E.y-B.y)*w};}
   else {// orthocentre of three points
     int f=rng()%N;while(f==a||f==b||f==d)f=rng()%N;P F=q[f];D a1=E.x-B.x,b1=E.y-B.y,c1=a1*F.x+b1*F.y,a2=F.x-B.x,b2=F.y-B.y,c2=a2*E.x+b2*E.y,dt=a1*b2-a2*b1;if(fabsl(dt)<1e-15)continue;q[a]={(c1*b2-c2*b1)/dt+G()*R*e*0.3L,(a1*c2-a2*c1)/dt+G()*R*e*0.3L};}
   // renormalise
   D mx=0;for(auto&z:q){z.x-=q[0].x*0;mx=max({mx,fabsl(z.x),fabsl(z.y)});}if(mx>20||mx<0.05)for(auto&z:q){z.x/=mx;z.y/=mx;}
   add(q);}
  if(rep.size()!=ln){ln=rep.size();last=s;} if((s&(s-1))==0||s%(S/10)==0)fprintf(stderr,"step %llu classes %zu last new %llu\n",s,rep.size(),last);}
 for(size_t i=0;i<rep.size();i++){printf("%llu %d",key[i],cnt[i]);for(auto&z:rep[i])printf(" %.18Lg %.18Lg",z.x,z.y);puts("");}
}
