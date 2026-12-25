// anneal n t k seed seconds: search half-integral points without 2-cycles in P_CM(n,t), k Steiner nodes of in-degree 2,
// others in-degree 1, that are vertices of P_BCR (rank of tight cuts alone = support size).
#include <bits/stdc++.h>
using namespace std;typedef long long ll;typedef unsigned long long u64;const ll P=1000003;
int n,t,k;int in_[14],ind[14];mt19937_64 R;static ll inv_[P];
double cost(){int out[14]={};for(int v=1;v<n;v++)for(int u=0;u<n;u++)if(in_[v]>>u&1)out[u]++;
 double pen=0;for(int v=t;v<n;v++)pen+=3*max(0,2*ind[v]-out[v]);if(out[0]<2)pen+=3;
 int T=(1<<t)-1;vector<pair<int,int>>S;for(int v=1;v<n;v++)for(int u=0;u<n;u++)if(in_[v]>>u&1)S.push_back({u,v});int c=S.size();
 vector<vector<ll>>piv;vector<int>pc;static int cr[1<<13];int worst=0,cnt=0;vector<int>tight;
 for(int W=2;W<(1<<n);W+=2){if(!(W&T))continue;int s=0;for(int w=W;w;w&=w-1){int v=__builtin_ctz(w);s+=__builtin_popcount(in_[v]&~W);if(s>2)break;}if(s<2){cnt++;worst=max(worst,2-s);}else if(s==2)tight.push_back(W);}
 if(cnt)return pen+20+5*worst+min(cnt,100)*0.1;
 int r=0;for(int W:tight){vector<ll>x(c);for(int j=0;j<c;j++)x[j]=(W>>S[j].second&1)&&!(W>>S[j].first&1);
  for(int i=0;i<r;i++)if(x[pc[i]]){ll f=x[pc[i]];for(int j=0;j<c;j++)x[j]=((x[j]-f*piv[i][j])%P+P)%P;}
  int p=0;while(p<c&&!x[p])p++;if(p==c)continue;ll iv=inv_[x[p]];for(auto&y:x)y=y*iv%P;piv.push_back(x);pc.push_back(p);r++;if(r==c)break;}
 return pen+(c-r);}
bool ok(int v,int s){if(s>>v&1)return false;for(int u=1;u<n;u++)if((s>>u&1)&&(in_[u]>>v&1))return false;return true;}
int main(int a,char**g){n=atoi(g[1]);t=atoi(g[2]);k=atoi(g[3]);R.seed(atoi(g[4]));double T0=atof(g[5]);inv_[1]=1;for(ll i=2;i<P;i++)inv_[i]=(P-P/i)*inv_[P%i]%P;
 auto st=chrono::steady_clock::now();set<string>seen;int runs=0,best=99;
 while(chrono::duration<double>(chrono::steady_clock::now()-st).count()<T0){runs++;
  memset(in_,0,sizeof in_);for(int v=1;v<n;v++)ind[v]=v<t||v>=n-k?2:1;
  for(int v=1;v<n;v++)for(int tr=0;tr<1000;tr++){int s=0;while(__builtin_popcount(s)<ind[v])s|=1<<(R()%n);if(ok(v,s)){in_[v]=s;break;}}
  double c=cost();int N=6000;for(int i=0;i<N&&c>0;i++){double tp=1.5*(1-i/(double)N)+0.15;int v=1+R()%(n-1);int o=in_[v];int u;do u=R()%n;while(!(o>>u&1));int w=R()%n;if(o>>w&1)continue;int s=(o^(1<<u))|(1<<w);
   if(!ok(v,s))continue;in_[v]=s;double d=cost();if(d<=c||exp((c-d)/tp)*1e9>R()%1000000000)c=d;else in_[v]=o;}
  best=min(best,(int)ceil(c));if(c<=0){string s;for(int v=1;v<n;v++)for(int u=0;u<n;u++)if(in_[v]>>u&1)s+=to_string(u)+","+to_string(v)+" ";if(seen.insert(s).second){printf("%d %d : %s\n",n,t,s.c_str());fflush(stdout);if(seen.size()>40)break;}}}
 fprintf(stderr,"n=%d t=%d k=%d runs=%d best=%d found=%zu\n",n,t,k,runs,best,seen.size());}
