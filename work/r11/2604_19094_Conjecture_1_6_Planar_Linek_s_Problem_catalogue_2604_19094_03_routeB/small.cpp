// exact small-vector pruning: nodes (h,d,x), |x|<=X, edge x'=mu x + c d. usage small keys K D X maxmu
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
int main(int argc,char**argv){int K=atoi(argv[2]),D=atoi(argv[3]),X=atoi(argv[4]);int MM=atoi(argv[5]);
 vector<array<int,4>>G;{ifstream f(argv[1]);array<int,4>a;while(f>>a[0]>>a[1]>>a[2]>>a[3])G.push_back(a);}
 vector<pair<int,int>>H,k;map<pair<int,int>,int>id;
 for(int b=1;b<=K;b++)for(int a=1;a<=b;a++)if(__gcd(a,b)==1){id[{a,b}]=H.size();H.push_back({a,b});for(int k1=0;k1<a;k1++)if((1+b*k1)%a==0){k.push_back({k1,(1+b*k1)/a});break;}}
 int W=2*D+1,NS=H.size()*W;
 set<array<int,5>>E; for(auto[p,q,r,t]:G){int det=p*t-q*r;if(!det)continue;
  for(int h=0;h<(int)H.size();h++){int x=p*H[h].first+q*H[h].second,y=r*H[h].first+t*H[h].second,mu=__gcd(x,y);if(mu<2||mu>MM||det%mu)continue;
   auto it=id.find({x/mu,y/mu});if(it==id.end())continue;int h2=it->second,lam=det/mu;if(abs(lam)>D)continue;
   int z=p*k[h].first+q*k[h].second;int c=(z-lam*k[h2].first)/H[h2].first;E.insert({h,h2,mu,lam,c});}}
 fprintf(stderr,"edges %zu\n",E.size());
 vector<vector<char>>g(NS,vector<char>(2*X+1,1));for(int d=-D;d<=0;d++)fill(g[d+D].begin(),g[d+D].end(),0);for(int h=0;h<(int)H.size();h++)fill(g[h*W+D].begin(),g[h*W+D].end(),0);
 for(int it=0;;it++){vector<vector<char>>n(NS,vector<char>(2*X+1,0));
  for(auto&[h,h2,mu,lam,c]:E)for(int d=-D;d<=D;d++)if(d&&abs(d*lam)<=D){auto&o=g[h*W+d+D];auto&t=n[h2*W+d*lam+D];
   for(int y=-X;y<=X;y++){ll num=y-(ll)c*d;if(num%mu)continue;ll x=num/mu;if(llabs(x)>X?!(h==0&&d<0):o[x+X])t[y+X]=1;}}
  ll rem=0;for(int s=0;s<NS;s++)for(int i=0;i<=2*X;i++){n[s][i]&=g[s][i];rem+=g[s][i]-n[s][i];}g=n;if(!rem)break;}
 for(int s=0;s<NS;s++){int d=s%W-D,h=s/W;if(d<=0)continue;vector<int>b;for(int i=0;i<=2*X;i++)if(!g[s][i])b.push_back(i-X);printf("%d %d d=%d bad %zu:",H[h].first,H[h].second,d,b.size());for(int i=0;i<(int)b.size()&&i<16;i++)printf(" %d",b[i]);puts("");}
}
