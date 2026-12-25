// good sets A_s in Z/m, covering tested mod L (m*mu | L). usage: fix keys K m L deltas(comma, abs)
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef unsigned char uc;
struct Tr{int mu;ll c;int o,m;};
int main(int argc,char**argv){int K=atoi(argv[2]),m=atoi(argv[3]),L=atoi(argv[4]);vector<int>ds;{stringstream ss(argv[5]);string w;while(getline(ss,w,',')){ds.push_back(stoi(w));ds.push_back(-stoi(w));}}
 vector<array<int,4>>G;{ifstream f(argv[1]);array<int,4>a;while(f>>a[0]>>a[1]>>a[2]>>a[3])G.push_back(a);}
 vector<pair<int,int>>H,k;map<pair<int,int>,int>id;
 for(int b=1;b<=K;b++)for(int a=1;a<=b;a++)if(__gcd(a,b)==1){id[{a,b}]=H.size();H.push_back({a,b});for(int k1=0;k1<a;k1++)if((1+b*k1)%a==0){k.push_back({k1,(1+b*k1)/a});break;}}
 int W=ds.size(),NS=H.size()*W;map<int,int>di;for(int i=0;i<W;i++)di[ds[i]]=i;
 vector<vector<Tr>>T(NS);vector<unordered_set<ll>>seen(NS);
 for(int gi=0;gi<(int)G.size();gi++){auto[p,q,r,t]=G[gi];int det=p*t-q*r;if(!det)continue;
  for(int h=0;h<(int)H.size();h++){int x=p*H[h].first+q*H[h].second,y=r*H[h].first+t*H[h].second,mu=__gcd(x,y);if(mu<2||L%((ll)mu*m)||det%mu)continue;
   auto it=id.find({x/mu,y/mu});if(it==id.end())continue;int h2=it->second,lam=det/mu;
   int z=p*k[h].first+q*k[h].second;ll c=(z-lam*k[h2].first)/H[h2].first;
   for(int i=0;i<W;i++){auto jt=di.find(lam*ds[i]);if(jt==di.end())continue;if(h==0&&ds[i]<0||h2==0&&jt->first<0)continue;
     int s=h2*W+jt->second,o=h*W+i;ll M=(ll)mu*m,cc=((c*ds[i])%M+M)%M;ll key=(cc*4096+mu)*NS+o;if(seen[s].insert(key).second)T[s].push_back({mu,cc,o,gi});}}}
 size_t tot=0;for(auto&v:T){tot+=v.size();sort(v.begin(),v.end(),[](auto&a,auto&b){return a.mu<b.mu;});}
 fprintf(stderr,"states %d trans %zu\n",NS,tot);
 vector<vector<uc>>A(NS);for(int s=0;s<NS;s++)A[s].assign(m,T[s].size()>0);
 vector<int>dirty(NS,1);
 for(int it=1;;it++){int rem=0;vector<int>nd(NS,0);
  for(int s=0;s<NS;s++){if(!count(A[s].begin(),A[s].end(),1))continue;
   vector<uc>u(L,0);ll need=0;for(int i=0;i<L;i++)need+=A[s][i%m];
   for(auto&e:T[s]){auto&B=A[e.o];int M=e.mu*m;for(int x=0;x<m;x++)if(B[x]){int st=((ll)x*e.mu+e.c)%M;if(!A[s][st%m])continue;for(int i=st;i<L;i+=M)if(!u[i]){u[i]=1;need--;}}if(!need)break;}
   if(need)for(int i=0;i<L;i++)if(!u[i]&&A[s][i%m]){A[s][i%m]=0;rem++;}}
  int live=0,full=0;double mean=0;for(auto&a:A){int c=count(a.begin(),a.end(),1);if(c)live++,mean+=c/(double)m,full+=c==m;}
  fprintf(stderr,"%d removed %d live %d full %d mean %.4f\n",it,rem,live,full,live?mean/live:0);if(!rem||!live)break;}
 for(int s=0;s<NS;s++){int c=count(A[s].begin(),A[s].end(),1);if(c){printf("%d %d %d: %d/%d ",H[s/W].first,H[s/W].second,ds[s%W],c,m);if(c>m/2){printf("bad");for(int i=0;i<m;i++)if(!A[s][i])printf(" %d",i);}else{printf("good");for(int i=0;i<m;i++)if(A[s][i])printf(" %d",i);}puts("");}}
}
