// exact number of rho for pi (backtracking); mode all m: min over all pi ; mode climb: hill-climb pi to minimise the count
#include <bits/stdc++.h>
using namespace std; int n,m;int s[80];long long cnt,cap,nodes;vector<int>p;bool usd[80];
static bool bad(int k){int c=s[k];int H=1e9,Hp=-1,L=-1,Lp=-1;for(int i=k-1;i>=0;i--){int x=s[i];if(x<c){if(L<x){if(L>=0&&Hp>=0&&Lp<Hp)return true;L=x;Lp=i;}}else if(x<H){H=x;Hp=i;}}return false;}
void rec(int g){if(cnt>=cap)return;if(g==m-1){cnt++;return;}for(int v=1;v<m;v++)if(!usd[v]){s[2*g+1]=2*v;nodes++;if(bad(2*g+1))continue;if(bad(2*g+2))continue;usd[v]=1;rec(g+1);usd[v]=0;}}
long long count(const vector<int>&q,long long c){p=q;m=p.size();n=2*m-1;for(int i=0;i<m;i++)s[2*i]=2*p[i]-1;memset(usd,0,sizeof usd);cnt=0;cap=c;rec(0);return cnt;}
int main(int a,char**v){string md=v[1];int M=atoi(v[2]);vector<int>q(M);iota(q.begin(),q.end(),1);
 if(md=="all"){long long b=1e18;map<long long,int>H;do{long long c=count(q,b==1e18?1e18:b+1);if(c<b){b=c;printf("m=%d count %lld:",M,c);for(int x:q)printf(" %d",x);puts("");fflush(stdout);}}while(next_permutation(q.begin(),q.end()));printf("m=%d MIN %lld\n",M,b);}
 else{mt19937 g(atoi(v[3]));double T=atof(v[4]);long long gl=1e18;auto t0=time(0);while(time(0)-t0<T){shuffle(q.begin(),q.end(),g);long long cur=count(q,1e6);int fail=0;while(fail<M*M&&time(0)-t0<T){auto r=q;int i=g()%M,j=g()%M;if(i==j)continue;if(g()%2)swap(r[i],r[j]);else{int x=r[i];r.erase(r.begin()+i);r.insert(r.begin()+j,x);}long long c=count(r,cur+1);if(c<=cur){if(c<cur)fail=0;else fail++;cur=c;q=r;}else fail++;if(cur<gl){gl=cur;printf("m=%d count %lld:",M,cur);for(int x:q)printf(" %d",x);puts("");fflush(stdout);if(!cur)return 0;}}}}}
