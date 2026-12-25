// usage: solve keys.txt K L D  ; keys: lines p q r t
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef unsigned char uc;
struct Tr{int mu,c,o,m;};
int main(int argc,char**argv){int K=atoi(argv[2]),L=atoi(argv[3]),D=atoi(argv[4]);
 vector<array<int,4>>G;{ifstream f(argv[1]);array<int,4>a;while(f>>a[0]>>a[1]>>a[2]>>a[3])G.push_back(a);}
 vector<pair<int,int>>H,k;map<pair<int,int>,int>id;
 for(int b=1;b<=K;b++)for(int a=1;a<=b;a++)if(__gcd(a,b)==1){id[{a,b}]=H.size();H.push_back({a,b});for(int k1=0;k1<a;k1++)if((1+b*k1)%a==0){k.push_back({k1,(1+b*k1)/a});break;}}
 int W=2*D+1,NS=H.size()*W;auto st=[&](int h,int d){return h*W+d+D;};
 vector<vector<Tr>>T(NS);
 vector<unordered_set<ll>>seen(NS);
 for(int gi=0;gi<(int)G.size();gi++){auto[p,q,r,t]=G[gi];int det=p*t-q*r;if(!det)continue;
  for(int h=0;h<(int)H.size();h++){int x=p*H[h].first+q*H[h].second,y=r*H[h].first+t*H[h].second,mu=__gcd(x,y);if(mu<2||L%mu||det%mu)continue;
   auto it=id.find({x/mu,y/mu});if(it==id.end())continue;int h2=it->second,lam=det/mu;if(abs(lam)>D)continue;
   int z=p*k[h].first+q*k[h].second;int num=z-lam*k[h2].first;assert(num%H[h2].first==0);int c=num/H[h2].first;
   for(int d=-D;d<=D;d++)if(d&&abs(lam*d)<=D){if(h==0&&d<0)continue;if(h2==0&&lam*d<0)continue;int cc=((c*d)%L+L)%L;int s=st(h2,lam*d),o=st(h,d);
     ll key=((ll)mu*L+cc)*NS+o;if(seen[s].insert(key).second)T[s].push_back({mu,cc,o,gi});}}}
 size_t tot=0;int live=0;for(auto&v:T){tot+=v.size();live+=!v.empty();}
 fprintf(stderr,"states %d trans %zu\n",live,tot);
 vector<vector<uc>>g(NS);for(int s=0;s<NS;s++)g[s].assign(L,T[s].size()>0);
 vector<int>cnt(NS);for(int s=0;s<NS;s++)cnt[s]=T[s].size()?L:0;
 for(auto&v:T)sort(v.begin(),v.end(),[](const Tr&a,const Tr&b){return a.mu<b.mu;});
 for(int it=1;;it++){map<pair<int,int>,vector<uc>>cache;ll rem=0;auto ng=g;
  for(int s=0;s<NS;s++)if(cnt[s]){vector<uc>u(L,0);int need=cnt[s];
   for(auto&e:T[s]){if(!cnt[e.o])continue;int m=L/e.mu;auto&A=cache[{e.o,e.mu}];if(A.empty()){A.assign(m,1);for(int i=0;i<L;i++)if(!g[e.o][i])A[i%m]=0;}
     for(int x=0;x<m;x++)if(A[x]){int i=(int)(((ll)x*e.mu+e.c)%L);if(!u[i]){u[i]=1;if(g[s][i])need--;}} if(!need)break;}
   for(int i=0;i<L;i++)if(g[s][i]&&!u[i]){ng[s][i]=0;rem++;}}
  g=ng;live=0;int full=0;double mean=0;for(int s=0;s<NS;s++){cnt[s]=accumulate(g[s].begin(),g[s].end(),0);if(cnt[s]){live++;full+=cnt[s]==L;mean+=cnt[s]/(double)L;}}
  fprintf(stderr,"%d removed %lld live %d full %d mean %.4f\n",it,rem,live,full,live?mean/live:0);
  if(!rem||!live)break;}
 for(int s=0;s<NS;s++)if(cnt[s]){int h=s/W,d=s%W-D;printf("%d %d %d %d :",H[h].first,H[h].second,d,cnt[s]);int c=0;for(int i=0;i<L&&c<12;i++)if(!g[s][i])printf(" %d",i),c++;puts("");}
}
