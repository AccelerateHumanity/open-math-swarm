// local search for small NON-AMPLE connected (locally maximal) domains
#include <bits/stdc++.h>
using namespace std; typedef array<signed char,12> P; int n,N; mt19937 g;
struct Dom{ vector<P> v; int p; };
static int tid[12][12][12];
struct St{ vector<array<unsigned char,4>> c; St():c(n*n*n){} 
 bool ins(const P&p,bool commit){ int r[12];for(int i=0;i<n;i++)r[p[i]]=i;
  for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int d=b+1;d<n;d++){auto&A=c[(a*n+b)*n+d];
   int pa=(r[b]<r[a])+(r[d]<r[a]),pb=(r[a]<r[b])+(r[d]<r[b]),pd=3-pa-pb;
   int x=A[0]|1<<pa,y=A[1]|1<<pb,z=A[2]|1<<pd; if(!commit){if(x==7&&y==7&&z==7)return false;}else A={(unsigned char)x,(unsigned char)y,(unsigned char)z,0};}
  return true;}};
Dom grow(const vector<P>&seed,int cap,int mode){ St s;set<P>D;vector<P>F;Dom R;
 auto push=[&](P p){for(int i=0;i+1<n;i++){swap(p[i],p[i+1]);if(!D.count(p))F.push_back(p);swap(p[i],p[i+1]);}};
 for(auto&p:seed){s.ins(p,true);D.insert(p);R.v.push_back(p);} for(auto&p:seed)push(p);
 while(!F.empty()){ int L=F.size(); int i=mode==0?g()%L:L-1-g()%min(L,mode); P p=F[i];F.erase(F.begin()+i); if(D.count(p)||!s.ins(p,false))continue; s.ins(p,true);D.insert(p);R.v.push_back(p);push(p); if((int)D.size()>cap){R.p=-1;return R;}}
 vector<char>inv(n*n);int m=0;for(auto&p:R.v)for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(!inv[p[i]*n+p[j]]){inv[p[i]*n+p[j]]=1;m++;} R.p=2*N-m;return R;}
int main(int c,char**v){n=atoi(v[1]);N=n*(n-1)/2;double T=atof(v[2]);g.seed(atoi(v[3]));auto t0=chrono::steady_clock::now();
 auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();}; P id{};for(int i=0;i<n;i++)id[i]=i;
 map<int,int> hist; int gb=1e9; int cap0=atoi(v[4]);
 while(el()<T){ Dom cur;do{cur=grow({id},cap0,g()%3?1+g()%(3*n):0);}while((cur.p<=0)&&el()<T); if(cur.p<=0)break; int stale=0;
  while(stale<1500&&el()<T){ // subtree
   set<P>S(cur.v.begin(),cur.v.end());vector<P>F{cur.v[g()%cur.v.size()]},seed;set<P>u; size_t k=1+g()%cur.v.size(); int lm=g()%2;
   while(!F.empty()&&seed.size()<k){int i=lm?F.size()-1-g()%min<size_t>(F.size(),3):g()%F.size();P p=F[i];F.erase(F.begin()+i);if(!u.insert(p).second)continue;seed.push_back(p);for(int i=0;i+1<n;i++){swap(p[i],p[i+1]);if(S.count(p)&&!u.count(p))F.push_back(p);swap(p[i],p[i+1]);}}
   int slack=g()%20==0?3:0;
   Dom q=grow(seed,cur.v.size()+slack,g()%3?1+g()%(2*n):0); if(q.p>0){ if(q.v.size()<cur.v.size())stale=0; else stale++; cur=q; hist[(int)q.v.size()]++;
     if((int)q.v.size()<gb||(int)q.v.size()==N+1){gb=min(gb,(int)q.v.size());printf("size %zu (N+1=%d) const %d%s\n",q.v.size(),N+1,q.p,(int)q.v.size()<=N+1?" <<<<<<":"");for(auto&p:q.v){for(int i=0;i<n;i++)printf("%d",p[i]);printf(" ");}puts("");fflush(stdout);if((int)q.v.size()<=N+1)return 0;}
   } else stale++; }
 }
 printf("n=%d N+1=%d:",n,N+1);int k=0;for(auto&h:hist)if(k++<8)printf(" %d:%d",h.first,h.second);puts("");}
