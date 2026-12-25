// states (h, d=+-D0): is every residue mod L reachable by one gadget from another state? usage full keys K L D0 ; iterates deletion of non-full states
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
int main(int argc,char**argv){int K=atoi(argv[2]),L=atoi(argv[3]),D=atoi(argv[4]);
 vector<array<int,4>>G;{ifstream f(argv[1]);array<int,4>a;while(f>>a[0]>>a[1]>>a[2]>>a[3])G.push_back(a);}
 vector<pair<int,int>>H,k;map<pair<int,int>,int>id;
 for(int b=1;b<=K;b++)for(int a=1;a<=b;a++)if(__gcd(a,b)==1){id[{a,b}]=H.size();H.push_back({a,b});for(int k1=0;k1<a;k1++)if((1+b*k1)%a==0){k.push_back({k1,(1+b*k1)/a});break;}}
 int NH=H.size();
 vector<set<array<int,4>>>E(2*NH); // target h2,sign -> (mu, c*d mod mu, h, sign)
 for(auto[p,q,r,t]:G){int det=p*t-q*r;if(!det)continue;for(int h=0;h<NH;h++){int x=p*H[h].first+q*H[h].second,y=r*H[h].first+t*H[h].second,mu=__gcd(x,y);if(mu<2||L%mu||abs(det)!=mu)continue;
   auto it=id.find({x/mu,y/mu});if(it==id.end())continue;int h2=it->second,lam=det/mu;int z=p*k[h].first+q*k[h].second;int c=(z-lam*k[h2].first)/H[h2].first;
   for(int s=-1;s<=1;s+=2){if(h==0&&s<0||h2==0&&lam*s<0)continue;E[2*h2+(lam*s>0)].insert({mu,((c*s*D)%mu+mu)%mu,h,(s>0)});}}}
 vector<char>al(2*NH,1);al[0]=0;
 for(int it=0;;it++){int k=0,n=0;auto na=al;for(int s=0;s<2*NH;s++)if(al[s]){vector<char>u(L,0);for(auto&[mu,c,h,sg]:E[s])if(al[2*h+sg])for(int i=c;i<L;i+=mu)u[i]=1;
   int b=L-accumulate(u.begin(),u.end(),0);if(b){na[s]=0;k++;}n++;
   printf(" (%d,%d)%c%d",H[s/2].first,H[s/2].second,s%2?'+':'-',b);if(b&&b<9)for(int i=0;i<L;i++)if(!u[i])printf("%s%d",i?",":":",i);}
  printf("\n-- iter %d: %d states, %d not full\n",it,n,k);al=na;if(!k||k==n)break;}
}
