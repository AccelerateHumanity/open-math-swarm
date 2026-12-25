// N(A)=|A|M/2-e(A). Tests max N = M^2/2, and gain G(z)=N(P u (P+z))-N(A), P=A cap z^perp
#include <bits/stdc++.h>
using namespace std; typedef vector<char> S; int k,M,V; mt19937_64 R(1);
inline int b(int x,int y){int m=M-1;return __builtin_parity(((x>>k)&(y&m))^((y>>k)&(x&m)));}
int N(const S&a){vector<int>p;for(int i=0;i<V;i++)if(a[i])p.push_back(i);int e=0;for(size_t i=0;i<p.size();i++)for(size_t j=0;j<i;j++)e+=b(p[i],p[j]);return (int)p.size()*M/2-e;}
int G(const S&a,int z,int n0){S c(V,0);for(int x=0;x<V;x++)if(a[x]&&!b(x,z))c[x]=c[x^z]=1;return N(c)-n0;}
struct St{int minmax=1e9;long minU=1e9,minA=1e9;int maxN=0;S wm,wu,wa;long cnt=0,badA=0,badU=0;
void add(const S&a){cnt++;int n0=N(a);maxN=max(maxN,n0);int mx=-1e9;long su=0,sa=0;for(int z=1;z<V;z++){int g=G(a,z,n0);mx=max(mx,g);su+=g;if(a[z])sa+=g;}
 if(mx<minmax){minmax=mx;wm=a;}if(su<minU){minU=su;wu=a;}if(sa<minA){minA=sa;wa=a;}badA+=sa<0;badU+=su<0;}
void pr(){printf("k=%d M=%d cnt=%ld maxN=%d (target %d) min_A max_z G=%d  minsum unif=%ld (neg %ld) minsum z in A=%ld (neg %ld)\n",k,M,cnt,maxN,M*M/2,minmax,minU,badU,minA,badA);
 for(auto w:{wm,wu,wa}){printf("  N=%d:",N(w));for(int i=0;i<V;i++)if(w[i])printf(" %d",i);puts("");}}};
int main(int c,char**v){k=atoi(v[1]);M=1<<k;V=M*M;long it=atol(v[2]);St s,o;
 if(k<=2){for(int m=0;m<(1<<V);m++)if(m&1){S a(V);for(int i=0;i<V;i++)a[i]=m>>i&1;s.add(a);}s.pr();return 0;}
 for(long t=0;t<it;t++){S a(V,0);double p=(R()%1000)/1000.0*4.0/M;for(int i=0;i<V;i++)a[i]=(R()%100000)<p*1e5;a[0]=1;
  // anneal on N at random temperature
  vector<int>d(V,0);for(int x=0;x<V;x++)for(int y=0;y<V;y++)d[x]+=a[y]&&b(x,y);
  double T=M/2.0*(R()%1000+1)/1000.0;int st=V*(R()%60);for(int q=0;q<st;q++){int x=1+R()%(V-1);int g=(M/2-d[x])*(a[x]?-1:1);double TT=T*(1-(double)q/st)+1e-9;if(g>=0||exp(g/TT)*1e9>(R()%1000000000)){a[x]^=1;int q2=a[x]?1:-1;for(int y=0;y<V;y++)if(b(x,y))d[y]+=q2;}}
  s.add(a);bool lo=true;for(int x=0;x<V;x++){int g=(M/2-d[x])*(a[x]?-1:1);if(g>0)lo=false;}if(lo)o.add(a);}
 s.pr();puts("local optima only");o.pr();}
