// Beam search: extend a maximal connected (peak-pit) Condorcet domain D on n elements by one new element.
// D' = all insertions of the new element obeying one peak-pit window per new triple. Accepted when D'|[n]=D and
// nothing can be added to D' (any addable order restricts into D because D is maximal), so D' is maximal.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long U; typedef vector<int> V; typedef vector<V> Dom;
int pat(int pa,int pb,int pc){ if(pa<pb&&pb<pc)return 0; if(pa<pc&&pc<pb)return 1; if(pc<pa&&pa<pb)return 2; if(pc<pb&&pb<pa)return 3; if(pb<pc&&pc<pa)return 4; return 5;}
int allowed[64],win6[6]; mt19937 g;
int fixedPairs(const Dom&D){int n=D[0].size(),f=0;for(int a=0;a<n;a++)for(int b=a+1;b<n;b++){bool x=false,y=false;for(auto&o:D){int pa=0,pb=0;for(int i=0;i<n;i++){if(o[i]==a)pa=i;if(o[i]==b)pb=i;}(pa<pb?x:y)=true;}if(!(x&&y))f++;}return f;}
Dom canon(const Dom&D){int n=D[0].size();Dom best;for(auto&r:D)for(int rv=0;rv<2;rv++){V l(n);for(int i=0;i<n;i++)l[r[i]]=rv?n-1-i:i;Dom E;for(auto&o:D){V q(n);for(int i=0;i<n;i++)q[rv?n-1-i:i]=l[o[i]];E.push_back(q);}sort(E.begin(),E.end());if(best.empty()||E<best)best=E;}return best;}
void extend(const Dom&D,int iters,set<Dom>&out,int maxsize,double T0){ int n=D[0].size(),nb=D.size(),N=nb*(n+1),W=(N+63)/64; int m=n*(n-1)/2;
  vector<U> bp(m*6*W,0),bw(m*6*W,0); vector<vector<U>> base(nb,vector<U>(W,0));
  Dom C; for(int d=0;d<nb;d++)for(int i=0;i<=n;i++){V o=D[d];o.insert(o.begin()+i,n);base[d][C.size()/64]|=1ULL<<(C.size()%64);C.push_back(o);}
  int t=0; for(int b=0;b<n;b++)for(int a=0;a<b;a++,t++)for(int p=0;p<N;p++){int q[3];for(int i=0;i<=n;i++){if(C[p][i]==a)q[0]=i;if(C[p][i]==b)q[1]=i;if(C[p][i]==n)q[2]=i;}int k=pat(q[0],q[1],q[2]);bp[(t*6+k)*W+p/64]|=1ULL<<(p%64);for(int r=0;r<6;r++)if(win6[r]>>k&1)bw[(t*6+r)*W+p/64]|=1ULL<<(p%64);}
  vector<U> cur(W),A(W); int sz,add,lost; auto eval=[&](const V&w){ for(int i=0;i<W;i++)cur[i]=~0ULL; if(N%64)cur[W-1]=(1ULL<<(N%64))-1; A=cur; for(int t=0;t<m;t++)for(int i=0;i<W;i++)cur[i]&=bw[(t*6+w[t])*W+i]; sz=0;for(U x:cur)sz+=__builtin_popcountll(x);
    lost=0; for(int d=0;d<nb;d++){bool ok=false;for(int i=d*(n+1)/64;i<=(d*(n+1)+n)/64;i++)if(cur[i]&base[d][i]){ok=true;break;} lost+=!ok;}
    for(int t=0;t<m;t++){int S=0;for(int k=0;k<6;k++)for(int i=0;i<W;i++)if(cur[i]&bp[(t*6+k)*W+i]){S|=1<<k;break;} int al=0;for(int k=0;k<6;k++)if(allowed[S|1<<k])al|=1<<k; if(al!=63)for(int i=0;i<W;i++){U x=0;for(int k=0;k<6;k++)if(al>>k&1)x|=bp[(t*6+k)*W+i];A[i]&=x;}}
    add=0;for(int i=0;i<W;i++)add+=__builtin_popcountll(A[i]&~cur[i]); return sz+add+5.0*lost;};
  V w(m); // start: new element at a consistent place = consistent with a random insertion
  int p0=g()%N; for(int t=0;t<m;t++){int r;do r=g()%6;while(!(bw[(t*6+r)*W+p0/64]>>(p0%64)&1));w[t]=r;}
  if(g()%4){ int x=g()%n; // twin start: the new element behaves like x towards all pairs not containing x
    auto patOf=[&](const V&o,int a,int b,int c){int q[3];for(int i=0;i<n;i++){if(o[i]==a)q[0]=i;if(o[i]==b)q[1]=i;if(o[i]==c)q[2]=i;}return pat(q[0],q[1],q[2]);};
    int t=0;for(int b=0;b<n;b++)for(int a=0;a<b;a++,t++)if(a!=x&&b!=x){int S=0;for(auto&o:D)S|=1<<patOf(o,a,b,x);for(int r=0;r<6;r++)if((S&~win6[r])==0)w[t]=r;}else w[t]=g()%6;}
  double c=eval(w); for(int s=0;s<iters;s++){double Te=T0*pow(0.2/T0,(double)s/iters);V w2=w;int k=1+(g()%3==0)+(g()%6==0)+(g()%12==0);while(k--)w2[g()%m]=g()%6;double c2=eval(w2);
    if(add==0&&lost==0&&sz<=maxsize){Dom E;for(int p=0;p<N;p++)if(cur[p/64]>>(p%64)&1)E.push_back(C[p]);out.insert(canon(E));}
    if(c2<=c||exp((c-c2)/Te)*4294967296.0>g()){w=w2;c=c2;}}
}
int main(int c,char**v){ // args: seedfile(orders as digits/letters, one domain per line) maxn secs_per_level beam seed slack onlynonample
  g.seed(atoi(v[5]));int maxn=atoi(v[2]);double secs=atof(v[3]);size_t beam=atoi(v[4]);int slack=atoi(v[6]);int nonamp=atoi(v[7]);int alpha=atoi(v[8]);
  for(int r=0;r<6;r++){win6[r]=0;for(int j=0;j<4;j++)win6[r]|=1<<((r+j)%6);}
  for(int m=0;m<64;m++){allowed[m]=0;int miss[9][2]={{0,1},{1,2},{2,3},{3,4},{4,5},{5,0},{0,3},{1,4},{2,5}}; for(auto&q:miss)if(!(m>>q[0]&1)&&!(m>>q[1]&1))allowed[m]=1;}
  vector<Dom> pool; {ifstream f(v[1]);string l;while(getline(f,l)){stringstream s(l);string x;Dom D;while(s>>x){V o;for(char h:x)o.push_back(h>='a'?h-'a'+9:h-'1');D.push_back(o);}if(D.size())pool.push_back(canon(D));}}
  while(true){ int n=pool[0][0].size(); if(n>=maxn)break; set<Dom> out; auto t0=chrono::steady_clock::now(); size_t i=0,runs=0; int bestgap=1000; 
    while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<secs){extend(pool[i%pool.size()],20000,out,(n+1)*n/2+1+slack,1+g()%5);i++;runs++;}
    vector<array<int,3>> key;vector<Dom> all; map<pair<int,int>,int> h; for(auto&E:out){int f=fixedPairs(E);if(nonamp&&!f)continue;int gap=(int)E.size()-(n+1)*n/2-1;h[{gap,f}]++;key.push_back({gap-(g()%2?f*alpha/10:0),-f,(int)all.size()});all.push_back(E);}
    if(c>9){ofstream df(string(v[9])+to_string(n+1)+".txt");for(auto&E:all){for(auto&o:E){for(int x:o)df<<(char)(x<9?'1'+x:'a'+x-9);df<<' ';}df<<"\n";}}
    sort(key.begin(),key.end()); printf("n=%d runs %zu found %zu; (gap,fixed):count",n+1,runs,all.size());int z=0;for(auto&x:h)if(z++<14)printf(" (%d,%d):%d",x.first.first,x.first.second,x.second);puts("");
    if(all.empty())break; pool.clear(); for(size_t j=0;j<key.size()&&j<beam;j++)pool.push_back(all[key[j][2]]);
    for(int j=0;j<2&&j<(int)pool.size();j++){printf("  size %zu:",pool[j].size());for(auto&o:pool[j]){printf(" ");for(int x:o)putchar(x<9?'1'+x:'a'+x-9);}puts("");}fflush(stdout);}
}
