// Exhaustive: sigma=(4i 4i+1 4i+2 4i+3); all fixed-point-free involutions a with every cycle of a*sigma of length 4.
// Checks each identity/step of the proof on every such labelled map (connected or not). Products right to left.
#include <cstdio>
#include <vector>
#include <cstdlib>
using namespace std; typedef vector<int> P;
int n; P a,s; long tot,conn,mincyc,bad,eq4;
P mul(const P&f,const P&g){P r(n);for(int i=0;i<n;i++)r[i]=f[g[i]];return r;}
P inv(const P&f){P r(n);for(int i=0;i<n;i++)r[f[i]]=i;return r;}
bool isfree(const P&f){for(int i=0;i<n;i++)if(f[i]==i)return false;return true;}
void leaf(){tot++;
 P S=inv(s),s2=mul(s,s),x=mul(s2,a),y=mul(mul(s,x),S),z=mul(x,y),Z=inv(z),X=inv(x);
 bool ok=mul(x,y)==mul(y,x)&&mul(mul(s,y),S)==X&&mul(mul(z,s),Z)==mul(mul(x,x),s)&&mul(mul(s2,X),s2)==x;
 P t=s,h=s2; for(int k=0;k<=2*n;k++){ok=ok&&isfree(t)&&isfree(h);t=mul(x,t);h=mul(x,h);}
 P rho=mul(a,s2),c(n,-1);int m=0;for(int i=0;i<n;i++)if(c[i]<0){for(int j=i;c[j]<0;j=rho[j])c[j]=m;m++;}
 for(int v=0;v<n;v+=4)for(int i=0;i<4;i++)for(int j=0;j<i;j++)ok=ok&&c[v+i]!=c[v+j];
 if(!ok)bad++; if(m<mincyc)mincyc=m; if(m==4)eq4++;
 vector<int> st{0};P seen(n,0);seen[0]=1;int cnt=1;while(st.size()){int u=st.back();st.pop_back();for(int w:{s[u],a[u]})if(!seen[w]){seen[w]=1;cnt++;st.push_back(w);}}
 conn+=cnt==n;}
bool good(int d){ // maximal partial phi-path through d
 int q=d,b=0;while(b<4){if(a[q]<0)break;int r=a[q],p=(r&~3)|((r+3)&3);q=p;b++;if(q==d)return b==4;}
 if(b==4)return false;int len=0;int u=q;while(a[s[u]]>=0){u=a[s[u]];if(++len>3)return false;}return true;}
void rec(){int i=0;while(i<n&&a[i]>=0)i++;if(i==n){leaf();return;}
 for(int j=i+1;j<n;j++)if(a[j]<0){a[i]=j;a[j]=i;if(good(i)&&good(j))rec();a[i]=a[j]=-1;}}
int main(int c,char**v){for(int N=1;N<=atoi(v[1]);N++){n=4*N;a.assign(n,-1);s.resize(n);for(int i=0;i<n;i++)s[i]=(i&~3)|((i+1)&3);
 tot=conn=bad=eq4=0;mincyc=1e9;rec();printf("N=%d maps=%ld connected=%ld min#cyc=%ld with4=%ld failures=%ld\n",N,tot,conn,mincyc,eq4,bad);fflush(stdout);}}
