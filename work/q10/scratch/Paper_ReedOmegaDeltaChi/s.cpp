// mode circ N0 N1 : all circulants C_n(S) (S up to multipliers); mode cay SEED SECONDS : random Cayley graphs of small permutation groups
#include <bits/stdc++.h>
using namespace std; typedef vector<vector<int>> G; mt19937 rng;
struct Col{const G&g;int n,c;vector<int>col;vector<vector<int>>cnt;long nodes,lim;
 Col(const G&g,int c,long lim):g(g),n(g.size()),c(c),col(n,-1),cnt(n,vector<int>(c,0)),nodes(0),lim(lim){}
 int rec(int done,int used){ if(done==n)return 1; if(++nodes>lim)return -1;
  int b=-1,bs=-1,cntb=0; for(int v=0;v<n;v++)if(col[v]<0){int s=0;for(int i=0;i<c;i++)s+=cnt[v][i]>0; if(s>bs)bs=s,b=v,cntb=1; else if(s==bs&&rng()%++cntb==0)b=v;}
  if(bs==c)return 0;
  vector<int>o; for(int i=0;i<min(c,used+1);i++)if(!cnt[b][i])o.push_back(i); 
  shuffle(o.begin(),o.end(),rng);
  for(int i:o){col[b]=i;for(int u:g[b])cnt[u][i]++; int r=rec(done+1,max(used,i+1)); if(r==1||r==-1){return r;} for(int u:g[b])cnt[u][i]--; col[b]=-1;}
  return 0;}
};
int colorable(const G&g,int c){ for(int t=0;t<30;t++){Col C(g,c,2000);int r=C.rec(0,0); if(r==1){ for(size_t v=0;v<g.size();v++)for(int u:g[v])if(C.col[u]==C.col[v]||C.col[v]<0)abort(); } if(r>=0)return r;} Col C(g,c,30000000);return C.rec(0,0);}
int clq(const vector<vector<char>>&A,vector<int> cand){int b=0;while(cand.size()){ if((int)cand.size()<=b)break; int v=cand.back();cand.pop_back();vector<int>d;for(int u:cand)if(A[v][u])d.push_back(u);b=max(b,1+clq(A,d));}return b;}
map<array<int,4>,long> stat; // Delta,omega,c,result
void test(const G&g,int om,const string&name){int D=g[0].size(),c=(om+D+2)/2; if(c>=D+(om<=D&&D>=3?0:1))return; int r=colorable(g,c); stat[{D,om,c,r}]++; if(r!=1)printf("%s n=%zu D=%d om=%d c=%d r=%d\n",name.c_str(),g.size(),D,om,c,r),fflush(stdout);}
int main(int a,char**v){ if(string(v[1])=="circ"){ for(int n=atoi(v[2]);n<=atoi(v[3]);n++){int h=n/2;long tot=0; vector<vector<int>>mul; for(int m=2;m<=h;m++)if(gcd(m,n)==1){vector<int>p(h);for(int i=1;i<=h;i++){int x=(long)i*m%n;p[i-1]=min(x,n-x)-1;}mul.push_back(p);}
   for(unsigned S=1;S<(1u<<h);S++){bool ok=1;for(auto&p:mul){unsigned T=0;for(int i=0;i<h;i++)if(S>>i&1)T|=1u<<p[i]; if(T<S){ok=0;break;}} if(!ok)continue; tot++;
    vector<vector<char>>A(n,vector<char>(n,0));G g(n);for(int i=0;i<n;i++)for(int d=1;d<=h;d++)if(S>>(d-1)&1){A[i][(i+d)%n]=A[(i+d)%n][i]=1;} for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(A[i][j])g[i].push_back(j);
    if(g[0].size()<5)continue; int om=1+clq(A,g[0]); test(g,om,"circ S="+to_string(S));} printf("n=%d classes=%ld\n",n,tot);fflush(stdout);} }
 else {rng.seed(atoi(v[2])); time_t t0=time(0);map<int,long>ords; typedef vector<int>P; while(time(0)-t0<atoi(v[3])){ int d=4+rng()%9; auto rp=[&]{P p(d);iota(p.begin(),p.end(),0);int k=1+rng()%d;for(int i=0;i<k;i++)swap(p[rng()%d],p[rng()%d]);return p;}; auto mulp=[&](const P&x,const P&y){P z(d);for(int i=0;i<d;i++)z[i]=x[y[i]];return z;};
   vector<P>gen;int ng=2+rng()%2;for(int i=0;i<ng;i++)gen.push_back(rp()); map<P,int>id;P e(d);iota(e.begin(),e.end(),0);vector<P>E{e};id[e]=0;bool big=0;for(size_t i=0;i<E.size()&&!big;i++)for(auto&q:gen){P z=mulp(E[i],q);if(!id.count(z)){id[z]=E.size();E.push_back(z);if(E.size()>130){big=1;break;}}} int n=E.size(); if(big||n<16)continue; 
   vector<vector<int>>M(n,vector<int>(n));vector<int>inv(n);for(int i=0;i<n;i++)for(int j=0;j<n;j++){M[i][j]=id[mulp(E[i],E[j])];if(!M[i][j])inv[i]=j;}
   for(int rep=0;rep<60;rep++){int D=rng()%2?5:5+rng()%8;int maxom=D==5?2:max(2,2*(D+1)/3);set<int>S;vector<vector<char>>A; for(int tr=0;tr<200&&(int)S.size()<D;tr++){int x=1+rng()%(n-1);if(S.count(x))continue; if(inv[x]!=x&&(int)S.size()+2>D)continue; set<int>T=S;T.insert(x);T.insert(inv[x]); if(D<=6||rng()%2){ // keep few triangles
        int tri=0;for(int p:T)for(int q:T)if(T.count(M[p][q]))tri++; if(D==5&&tri)continue; if(tri>D&&rng()%3)continue;} S=T;}
     if((int)S.size()!=D)continue; G g(n);A.assign(n,vector<char>(n,0));for(int i=0;i<n;i++)for(int s:S)g[i].push_back(M[i][s]),A[i][M[i][s]]=1; int om=1+clq(A,g[0]); if(om>maxom)continue; ords[n]++; string nm="cay S:";for(int s:S){nm+=" (";for(int x:E[s])nm+=to_string(x)+",";nm+=")";} test(g,om,nm);} }
   for(auto&x:ords)printf("ord%d:%ld ",x.first,x.second);puts(""); }
 for(auto&x:stat)printf("D=%d om=%d c=%d result=%d count=%ld\n",x.first[0],x.first[1],x.first[2],x.first[3],x.second);}
