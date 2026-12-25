// minimax height at which a quiver of height<=B can reach an acyclic one, inside height<=B
#include <bits/stdc++.h>
using namespace std; typedef long long ll; int B,W;
static const int I[6]={0,0,0,1,1,2},J[6]={1,2,3,2,3,3};
inline unsigned enc(const int*v){unsigned r=0;for(int i=0;i<6;i++)r=r*W+(v[i]+B);return r;}
inline void dec(unsigned r,int*v){for(int i=5;i>=0;i--){v[i]=(int)(r%W)-B;r/=W;}}
inline int ht(const int*v){int m=0;for(int i=0;i<6;i++)m=max(m,abs(v[i]));return m;}
void mut(const int*v,int k,int*w){int b[4][4]={};for(int i=0;i<6;i++){b[I[i]][J[i]]=v[i];b[J[i]][I[i]]=-v[i];}
 for(int i=0;i<6;i++){int a=I[i],c=J[i];if(a==k||c==k)w[i]=-v[i];else{int x=b[a][k],y=b[k][c];w[i]=v[i]+((x>0&&y>0)?x*y:(x<0&&y<0)?-x*y:0);}}}
bool acyc(const int*v){int b[4][4]={};for(int i=0;i<6;i++){b[I[i]][J[i]]=v[i];b[J[i]][I[i]]=-v[i];}
 int al=15;for(int r=0;r<4;r++){bool f=false;for(int i=0;i<4&&!f;i++)if(al>>i&1){bool s=true;for(int j=0;j<4;j++)if((al>>j&1)&&b[j][i]>0)s=false;if(s){al&=~(1<<i);f=true;}}if(!f)return false;}return true;}
int main(int c,char**a){B=atoi(a[1]);W=2*B+1;ll N=1;for(int i=0;i<6;i++)N*=W;vector<uint8_t>L(N,255);
 vector<vector<unsigned>>st(B+1);int v[6],w[6];
 vector<uint8_t> A(N);for(ll r=0;r<N;r++){dec(r,v);A[r]=acyc(v)?ht(v):255;}
 for(int h=0;h<=B;h++){vector<unsigned>s=move(st[h]);
  auto go=[&](){while(!s.empty()){unsigned r=s.back();s.pop_back();if(L[r]!=255)continue;L[r]=h;dec(r,v);for(int k=0;k<4;k++){mut(v,k,w);int g=ht(w);if(g>B)continue;unsigned e=enc(w);if(L[e]!=255)continue;if(g<=h)s.push_back(e);else st[g].push_back(e);}}};
  go();for(ll r=0;r<N;r++)if(A[r]==h&&L[r]==255){s.push_back(r);go();}
  ll bad=0,un=0,tot=0;for(ll r=0;r<N;r++)if(L[r]==h){tot++;dec(r,v);if(ht(v)<h){if(bad++<5){printf("CEX ht %d level %d:",ht(v),h);for(int i=0;i<6;i++)printf(" %d",v[i]);puts("");}}}
  printf("h=%d reached %lld bad %lld\n",h,tot,bad);fflush(stdout);}
}
