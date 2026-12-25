// Binary matroid [I | M], A = unit vectors, B = columns of M (rank r).
// An alternating order e_1..e_2r is good iff every nonempty subset without two consecutive
// elements has nonzero sum, iff e_i is not in S_{i-2}, S_i = S_{i-1} u (e_i + S_{i-2}), S_0={0}.
// Hill climbing on the number of good orders (all matrices M invertible).
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef vector<int> V;
template<int R> struct Solver{
 static const int W=(1<<R)<=64?1:(1<<R)/64; struct BS{u64 w[W];
  bool t(int x)const{return w[x>>6]>>(x&63)&1;}};
 static u64 sh(u64 v,int x){static const u64 m[6]={0x5555555555555555ull,0x3333333333333333ull,0x0f0f0f0f0f0f0f0full,0x00ff00ff00ff00ffull,0x0000ffff0000ffffull,0xffffffffull};
  for(int k=0;k<6;k++)if(x>>k&1)v=((v&m[k])<<(1<<k))|((v>>(1<<k))&m[k]);return v;}
 int e[2][R]; u64 cnt,lim,nodes,nlim; V sol,cur; 
 void go(int side,int pos,int ua,int ub,const BS&s1,const BS&s2){ // s1=S_{i-1}, s2=S_{i-2}
  if(cnt>=lim||nodes>=nlim)return; nodes++;
  if(pos==2*R){cnt++;sol=cur;return;}
  int u[2]={ua,ub};
  int bad=0,bs=-1,bi=-1;
  for(int s=0;s<2;s++)for(int i=0;i<R;i++)if(!(u[s]>>i&1)&&s1.t(e[s][i])){bad++;bs=s;bi=i;}
  if(bad>1||(bad==1&&bs!=side))return;
  for(int i=0;i<R;i++)if(!(u[side]>>i&1)){
   if(bad&&i!=bi)continue; int x=e[side][i]; if(s2.t(x))continue;
   BS n;int hi=x>>6,lo=x&63;for(int w=0;w<W;w++)n.w[w]=s1.w[w]|sh(s2.w[w^hi],lo);
   cur.push_back(side*R+i);
   go(1-side,pos+1,side?ua:ua|1<<i,side?ub|1<<i:ub,n,s1);
   cur.pop_back();
  }}
 u64 run(const int*M,u64 L,u64 NL=~0ull){ for(int i=0;i<R;i++)e[0][i]=1<<i,e[1][i]=M[i];
  cnt=0;lim=L;nodes=0;nlim=NL;cur.clear();BS z;memset(&z,0,sizeof z);z.w[0]=1;
  // S_{-1} := {0}: first element must be nonzero
  go(0,0,0,0,z,z);go(1,0,0,0,z,z);return cnt;}
};
template<int R> void climb(int seed,double T,u64 nl){
 mt19937_64 g(seed);Solver<R> s;auto t0=time(0);u64 best=~0ull;
 auto inv=[&](const int*M){V v(M,M+R);int rk=0;for(int b=0;b<R;b++){int p=-1;for(int i=rk;i<R;i++)if(v[i]>>b&1){p=i;break;}if(p<0)return false;swap(v[p],v[rk]);for(int i=0;i<R;i++)if(i!=rk&&v[i]>>b&1)v[i]^=v[rk];rk++;}return true;};
 while(time(0)-t0<T){int M[R];do{for(int i=0;i<R;i++)M[i]=g()%(1<<R);}while(!inv(M));
  u64 c=s.run(M,~0ull,nl);u64 c0=c;int st=0;
  while(st<4*R*R&&time(0)-t0<T){int N[R];memcpy(N,M,sizeof N);int k=1+g()%3;while(k--)N[g()%R]^=1<<(g()%R);if(!inv(N)){st++;continue;}
   u64 d=s.run(N,c+1,nl);if(s.nodes>=nl){st++;continue;}if(d<=c){if(d<c)st=0;else st++;c=d;memcpy(M,N,sizeof N);}else st++;
   if(c==0)break;}
  if(c<best||c==0){best=c;printf("r=%d start %llu -> %llu :",R,c0,c);for(int i=0;i<R;i++)printf(" %d",M[i]);puts("");fflush(stdout);}
 }
 printf("r=%d final best %llu\n",R,best);}
int main(int c,char**v){int r=atoi(v[1]),s=atoi(v[2]);double T=atof(v[3]);u64 nl=c>4?atoll(v[4]):~0ull;
 if(r==4)climb<4>(s,T,nl);if(r==5)climb<5>(s,T,nl);if(r==6)climb<6>(s,T,nl);if(r==7)climb<7>(s,T,nl);if(r==8)climb<8>(s,T,nl);if(r==9)climb<9>(s,T,nl);if(r==10)climb<10>(s,T,nl);}
