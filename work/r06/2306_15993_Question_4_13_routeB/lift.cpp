// search for small non-ample connected locally-maximal domains, lifting degree m -> m+1 from a pool
#include <bits/stdc++.h>
using namespace std; const int M=16; typedef array<signed char,M> P; int n,N; mt19937 g;
struct Dom{ vector<P> v; int p; };
struct St{ vector<array<unsigned char,3>> c; St():c(n*n*n,{0,0,0}){} 
 bool ins(const P&p,bool commit){ int r[M];for(int i=0;i<n;i++)r[p[i]]=i;
  for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int d=b+1;d<n;d++){auto&A=c[(a*n+b)*n+d];
   int pa=(r[b]<r[a])+(r[d]<r[a]),pb=(r[a]<r[b])+(r[d]<r[b]),pd=3-pa-pb;
   int x=A[0]|1<<pa,y=A[1]|1<<pb,z=A[2]|1<<pd; if(!commit){if(x==7&&y==7&&z==7)return false;}else A={(unsigned char)x,(unsigned char)y,(unsigned char)z};}
  return true;}};
Dom grow(const vector<P>&seed,int cap,int mode){ St s;set<P>D;vector<P>F;Dom R;
 auto push=[&](P p){int o=n>1?g()%(n-1):0;for(int k=0;k+1<n;k++){int i=(k+o)%(n-1);swap(p[i],p[i+1]);if(!D.count(p))F.push_back(p);swap(p[i],p[i+1]);}};
 for(auto&p:seed){s.ins(p,true);D.insert(p);R.v.push_back(p);} for(auto&p:seed)push(p);
 while(!F.empty()){ int L=F.size(); int i=mode==0?g()%L:L-1-g()%min(L,mode); P p=F[i];F.erase(F.begin()+i); if(D.count(p)||!s.ins(p,false))continue; s.ins(p,true);D.insert(p);R.v.push_back(p);push(p); if((int)D.size()>cap){R.p=-1;return R;}}
 vector<char>inv(n*n);int m=0;for(auto&p:R.v)for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(!inv[p[i]*n+p[j]]){inv[p[i]*n+p[j]]=1;m++;} R.p=2*N-m;return R;}
vector<P> sub(const vector<P>&v){set<P>S(v.begin(),v.end()),u;vector<P>F{v[g()%v.size()]},seed;size_t k=(g()%2)?v.size()-min<size_t>(v.size()-1,g()%12):1+g()%v.size();int lm=g()%2;
 while(!F.empty()&&seed.size()<k){int i=lm?F.size()-1-g()%min<size_t>(F.size(),3):g()%F.size();P p=F[i];F.erase(F.begin()+i);if(!u.insert(p).second)continue;seed.push_back(p);for(int i=0;i+1<n;i++){swap(p[i],p[i+1]);if(S.count(p)&&!u.count(p))F.push_back(p);swap(p[i],p[i+1]);}}return seed;}
int main(int c,char**v){int n1=atoi(v[1]);double T=atof(v[2]);g.seed(atoi(v[3]));
 vector<Dom> pool; // start degree 5 random
 for(n=6;n<=n1;n++){N=n*(n-1)/2;auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  vector<Dom> best; int gb=1e9; double Tn=n==6?20:T; map<int,int>h;
  auto keep=[&](const Dom&q){int s=q.v.size();h[s]++;if(s<gb){gb=s;} best.push_back(q);if(best.size()>400){stable_sort(best.begin(),best.end(),[](auto&a,auto&b){return a.v.size()<b.v.size();});best.resize(60);}};
  while(el()<Tn){ Dom cur; if(n==6){P id{};for(int i=0;i<n;i++)id[i]=i;cur=grow({id},60,1+g()%12);if(cur.p<=0)continue;}
   else {const Dom&b=pool[min(g()%pool.size(),g()%pool.size())];int e=g()%(n+1),where=g()%2;vector<P>sd;for(auto&p:b.v){P q{};int k=0;if(e==n-1)q[k++]=n-1; for(int i=0;i<n-1;i++){if(p[i]==e&&!where)q[k++]=n-1;q[k++]=p[i];if(p[i]==e&&where)q[k++]=n-1;}if(e==n)q[k++]=n-1;sd.push_back(q);}
     if(g()%2)sd=sub(sd); cur=grow(sd,3*N,1+g()%(2*n));if(cur.p<=0)continue;}
   keep(cur);int stale=0;double temp=(g()%3)*0.7;
   while(stale<500&&el()<Tn){Dom q=grow(sub(cur.v),cur.v.size()+4,g()%4?1+g()%(2*n):0);if(q.p<=0){stale++;continue;}int d=(int)q.v.size()-(int)cur.v.size();if(d<0)stale=0;else stale++;if(d<=0||(temp>0&&exp(-d/temp)*1e6>g()%1000000)){cur=q;keep(cur);}}
  }
  stable_sort(best.begin(),best.end(),[](auto&a,auto&b){return a.v.size()<b.v.size();});if(best.size()>60)best.resize(60);pool=best;
  printf("n=%d best %d gap %d const %d hist",n,gb,gb-N-1,best[0].p);int k=0;for(auto&x:h)if(k++<5)printf(" %d:%d",x.first,x.second);puts("");for(auto&p:best[0].v){for(int i=0;i<n;i++)putchar("0123456789abcdef"[p[i]]);putchar(' ');}puts("");fflush(stdout);}
}
