// Random binary [I|M], rank r: DFS nodes needed to find a good alternating order (randomised), or exhaustion.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
int R;size_t W;int e[2][32];u64 nodes,NL;bool found;vector<int>cur;vector<vector<u64>> S;mt19937_64 g;
static u64 sh(u64 v,int x){static const u64 m[6]={0x5555555555555555ull,0x3333333333333333ull,0x0f0f0f0f0f0f0f0full,0x00ff00ff00ff00ffull,0x0000ffff0000ffffull,0xffffffffull};
  for(int k=0;k<6;k++)if(x>>k&1)v=((v&m[k])<<(1<<k))|((v>>(1<<k))&m[k]);return v;}
#define T(s,x) (S[s][(x)>>6]>>((x)&63)&1)
void go(int side,int pos,int ua,int ub){ // S[pos+1]=S_{i-1}, S[pos]=S_{i-2}
 if(found||nodes>=NL)return;nodes++;if(pos==2*R){found=true;return;}
 int u[2]={ua,ub},bad=0,bs=-1,bi=-1;
 for(int s=0;s<2;s++)for(int i=0;i<R;i++)if(!(u[s]>>i&1)&&T(pos+1,e[s][i])){bad++;bs=s;bi=i;}
 if(bad>1||(bad==1&&bs!=side))return;
 // order children by growth of S (smallest first)
 vector<pair<int,int>>c;auto&n=S[pos+2];auto&a=S[pos+1];auto&b=S[pos];
 for(int i=0;i<R;i++)if(!(u[side]>>i&1)&&(!bad||i==bi)&&!T(pos,e[side][i])){int x=e[side][i],hi=x>>6,lo=x&63,k=0;for(size_t w=0;w<W;w++)k+=__builtin_popcountll(a[w]|sh(b[w^hi],lo));c.push_back({k,i});}
 sort(c.begin(),c.end());
 for(auto&p:c){int i=p.second,x=e[side][i],hi=x>>6,lo=x&63;for(size_t w=0;w<W;w++)n[w]=a[w]|sh(b[w^hi],lo);
  cur.push_back(side*R+i);go(1-side,pos+1,side?ua:ua|1<<i,side?ub|1<<i:ub);if(found)return;cur.pop_back();}}
int main(int c,char**v){R=atoi(v[1]);g.seed(atoi(v[2]));int N=atoi(v[3]);NL=atoll(v[4]);W=(1<<R)/64;S.assign(2*R+3,vector<u64>(W));
 for(int t=0;t<N;t++){int M[32];while(1){for(int i=0;i<R;i++)M[i]=g()%(1<<R);vector<int>x(M,M+R);int rk=0;for(int b=0;b<R;b++){int p=-1;for(int i=rk;i<R;i++)if(x[i]>>b&1)p=i;if(p<0)break;swap(x[p],x[rk]);for(int i=0;i<R;i++)if(i!=rk&&x[i]>>b&1)x[i]^=x[rk];rk++;}if(rk==R)break;}
  for(int i=0;i<R;i++)e[0][i]=1<<i,e[1][i]=M[i];
  nodes=0;found=false;cur.clear();fill(S[0].begin(),S[0].end(),0);S[0][0]=1;S[1]=S[0];go(0,0,0,0);if(!found)go(1,0,0,0);
  printf("r=%d %s nodes=%llu",R,found?"found":nodes>=NL?"LIMIT":"NONE",nodes);if(!found&&nodes<NL)for(int i=0;i<R;i++)printf(" %d",M[i]);puts("");fflush(stdout);}}
