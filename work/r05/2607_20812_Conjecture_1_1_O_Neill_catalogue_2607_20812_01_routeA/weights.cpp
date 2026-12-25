#include <bits/stdc++.h>
using namespace std; typedef vector<char> S; int k,M,V; mt19937_64 R(7);
inline int b(int x,int y){int m=M-1;return __builtin_parity(((x>>k)&(y&m))^((y>>k)&(x&m)));}
int N(const S&a){vector<int>p;for(int i=0;i<V;i++)if(a[i])p.push_back(i);int e=0;for(size_t i=0;i<p.size();i++)for(size_t j=0;j<i;j++)e+=b(p[i],p[j]);return (int)p.size()*M/2-e;}
int G(const S&a,int z,int n0){S c(V,0);for(int x=0;x<V;x++)if(a[x]&&!b(x,z))c[x]=c[x^z]=1;return N(c)-n0;}
const int NW=12;const char*nm[NW]={"unif","A","r","r0(all reps)","r^2","argmax r (worst)","argmax r(best)","argmin d worst","argmin d best","max","r on A","argmin d in A best"};
long mn[NW],neg[NW];S wsx[NW];long cnt=0;bool opt;
void add(const S&a){cnt++;int n0=N(a);vector<long>g(V),r(V),r0(V),d(V);int n=0;for(int x=0;x<V;x++)n+=a[x];
 for(int z=1;z<V;z++){g[z]=G(a,z,n0);for(int x=0;x<V;x++)if(a[x]){d[z]+=b(x,z);if(a[x^z]){r0[z]++;if(!b(x,z))r[z]++;}}}
 long s[NW]={0};long mr=*max_element(r.begin()+1,r.end()),md=*min_element(d.begin()+1,d.end()),mda=1e9;for(int z=1;z<V;z++)if(a[z])mda=min(mda,d[z]);
 s[5]=1e9;s[6]=-1e9;s[7]=1e9;s[8]=-1e9;s[9]=-1e9;s[11]=mda==1e9?0:-1e9;
 for(int z=1;z<V;z++){long q=g[z];s[0]+=q;s[1]+=a[z]*q;s[2]+=r[z]*q;s[3]+=r0[z]*q;s[4]+=r[z]*r[z]*q;if(r[z]==mr)s[5]=min(s[5],q),s[6]=max(s[6],q);if(d[z]==md)s[7]=min(s[7],q),s[8]=max(s[8],q);s[9]=max(s[9],q);s[10]+=a[z]*r[z]*q;if(a[z]&&d[z]==mda)s[11]=max(s[11],q);}
 for(int i=0;i<NW;i++){if(s[i]<0)neg[i]++;if(s[i]<mn[i]){mn[i]=s[i];wsx[i]=a;}}}
int main(int c,char**v){k=atoi(v[1]);M=1<<k;V=M*M;long it=atol(v[2]);bool loc=atoi(v[3]);
 auto lopt=[&](const S&a){for(int x=0;x<V;x++){int d=0;for(int y=0;y<V;y++)d+=a[y]&&b(x,y);if((M/2-d)*(a[x]?-1:1)>0)return false;}return true;};
 if(k<=2){for(int m=1;m<(1<<V);m+=2){S a(V);for(int i=0;i<V;i++)a[i]=m>>i&1;if(!loc||lopt(a))add(a);}}
 else for(long t=0;t<it;t++){S a(V,0);double p=(R()%1000)/1000.0*4.0/M;for(int i=0;i<V;i++)a[i]=(R()%100000)<p*1e5;a[0]=1;
  vector<int>d(V,0);for(int x=0;x<V;x++)for(int y=0;y<V;y++)d[x]+=a[y]&&b(x,y);
  double T=M/2.0*(R()%1000+1)/1000.0;int st=V*(R()%60);for(int q=0;q<st;q++){int x=1+R()%(V-1);int g=(M/2-d[x])*(a[x]?-1:1);double TT=T*(1-(double)q/st)+1e-9;if(g>=0||exp(g/TT)*1e9>(R()%1000000000)){a[x]^=1;int q2=a[x]?1:-1;for(int y=0;y<V;y++)if(b(x,y))d[y]+=q2;}}
  if(!loc||lopt(a))add(a);}
 printf("k=%d local=%d cnt=%ld\n",k,loc,cnt);for(int i=0;i<NW;i++){printf("%-22s min=%ld neg=%ld :",nm[i],mn[i],neg[i]);if(mn[i]<0&&k<=3){printf("N=%d ",N(wsx[i]));for(int x=0;x<V;x++)if(wsx[i][x])printf(" %d",x);}puts("");}}
