// Local search for small maximal connected (peak-pit) Condorcet domains that are not ample.
// usage: search n seed seconds seedfile   (seedfile lines: words of degree n or n-1, digits)
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u; typedef vector<u> B;
int n,W,NP,NT; vector<vector<signed char>> P; vector<array<int,3>> T; vector<vector<unsigned char>> pid; // pid[t][r]
int pp[6][3]={{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}}; int aPP[64],aAll[64]; vector<vector<B>> un; // un[t][allowmask]
mt19937_64 rng;
int allow(int m,bool pponly){int r=0;for(int x=0;x<3;x++)for(int i=0;i<3;i++){if(pponly&&i==1)continue;int c=0;for(int p=0;p<6;p++)if(pp[p][i]!=x)c|=1<<p;if((m&~c)==0)r|=c;}return r;}
const B& uni(int t,int a){auto&b=un[t][a];if(b.empty()){b.assign(W,0);for(int r=0;r<NP;r++)if(a>>pid[t][r]&1)b[r>>6]|=1ull<<(r&63);}return b;}
struct S{vector<int>o;vector<int>m;double sc;};
bool ampleMissing(const S&s){for(int a=0;a<n;a++)for(int b=a+1;b<n;b++){int f=0;for(int r:s.o){for(int i=0;i<n;i++){if(P[r][i]==a){f|=1;break;}if(P[r][i]==b){f|=2;break;}}if(f==3)break;}if(f!=3)return true;}return false;}
map<vector<signed char>,int> id;
double LG=3,LH=0.5; int G,H,AA;
double score(const S&s){ // minimise over alternatives a that miss a partner
  static vector<char> in; if(in.empty())in.assign(NP,0); for(int r:s.o)in[r]=1; double best=1e9;
  for(int a=0;a<n;a++){bool part=false;for(int b=0;b<n&&!part;b++)if(b!=a){int f=0;for(int r:s.o){for(int i=0;i<n;i++){if(P[r][i]==a){f|=1;break;}if(P[r][i]==b){f|=2;break;}}if(f==3)break;}if(f!=3)part=true;}
    if(!part)continue; int str=0,dg=0;map<int,int>cell;for(int r:s.o){auto w=P[r];int i=0,ms=0;while(w[i]!=a){ms|=1<<w[i];i++;}cell[ms]++;if(i+1<n){swap(w[i],w[i+1]);if(in[id[w]]){dg++;if(i+2<n){swap(w[i+1],w[i+2]);if(in[id[w]])str++;}}}}
    int mc=99;for(auto&x:cell)mc=min(mc,x.second);int g=str+mc-1,h=dg-(n-1);double z=LG*g+LH*h;if(z<best){best=z;G=g;H=h;AA=a;}}
  for(int r:s.o)in[r]=0; return best+(int)s.o.size()-(n*(n-1)/2+1);}

void extend(S&s,int K){ // K candidates examined per step
  s.m.assign(NT,0);for(int r:s.o)for(int t=0;t<NT;t++)s.m[t]|=1<<pid[t][r];
  B L(W,~0ull);if(NP&63)L[W-1]=(1ull<<(NP&63))-1;for(int t=0;t<NT;t++){const B&b=uni(t,aPP[s.m[t]]);for(int w=0;w<W;w++)L[w]&=b[w];}
  for(int r:s.o)L[r>>6]&=~(1ull<<(r&63));
  vector<int>c;
  while(true){c.clear();for(int w=0;w<W;w++){u x=L[w];while(x){c.push_back(w*64+__builtin_ctzll(x));x&=x-1;}}
    if(c.empty())break;
    int best=-1;long bs=1L<<60;int k=min<int>(K,c.size());
    // free ones (no law change) first
    int fr=-1;for(int r:c){bool f=true;for(int t=0;t<NT;t++)if(!(s.m[t]>>pid[t][r]&1)){f=false;break;}if(f){fr=r;break;}}
    if(fr>=0)best=fr;else for(int j=0;j<k;j++){swap(c[j],c[j+rng()%(c.size()-j)]);int r=c[j];vector<const B*>q;for(int t=0;t<NT;t++){int nm=s.m[t]|1<<pid[t][r];if(aPP[nm]!=aPP[s.m[t]])q.push_back(&uni(t,aPP[nm]));}
      long z=0;for(int w=0;w<W;w++){u x=L[w];if(!x)continue;for(auto b:q)x&=(*b)[w];z+=__builtin_popcountll(x);}if(z<bs){bs=z;best=r;}}
    for(int t=0;t<NT;t++){int nm=s.m[t]|1<<pid[t][best];if(nm!=s.m[t]){if(aPP[nm]!=aPP[s.m[t]]){const B&b=uni(t,aPP[nm]);for(int w=0;w<W;w++)L[w]&=b[w];}s.m[t]=nm;}}
    s.o.push_back(best);L[best>>6]&=~(1ull<<(best&63));}
}
bool cdmax(const S&s){B L(W,~0ull);if(NP&63)L[W-1]=(1ull<<(NP&63))-1;for(int t=0;t<NT;t++){const B&b=uni(t,aAll[s.m[t]]);for(int w=0;w<W;w++)L[w]&=b[w];}size_t c=0;for(u x:L)c+=__builtin_popcountll(x);return c==s.o.size();}
bool conn(const S&s){set<int>q(s.o.begin(),s.o.end());vector<int>st{s.o[0]};q.erase(s.o[0]);while(st.size()){auto w=P[st.back()];st.pop_back();for(int i=0;i+1<n;i++){swap(w[i],w[i+1]);auto it=q.find(id[w]);if(it!=q.end()){st.push_back(*it);q.erase(it);}swap(w[i],w[i+1]);}}return q.empty();}
int main(int c,char**v){int argc_=c;n=atoi(v[1]);rng.seed(atoi(v[2]));double T0=atof(v[3]);
 for(int m=0;m<64;m++){aPP[m]=allow(m,true);aAll[m]=allow(m,false);}
 vector<signed char>q(n);iota(q.begin(),q.end(),0);do{id[q]=P.size();P.push_back(q);}while(next_permutation(q.begin(),q.end()));NP=P.size();W=(NP+63)/64;
 for(int k=2;k<n;k++)for(int j=1;j<k;j++)for(int i=0;i<j;i++)T.push_back({i,j,k});NT=T.size();pid.assign(NT,vector<unsigned char>(NP));un.assign(NT,vector<B>(64));
 for(int r=0;r<NP;r++){int pos[16];for(int i=0;i<n;i++)pos[(int)P[r][i]]=i;for(int t=0;t<NT;t++){int a=pos[T[t][0]],b=pos[T[t][1]],d=pos[T[t][2]];pid[t][r]=a<b?(b<d?0:(a<d?1:4)):(a<d?2:(b<d?3:5));}}
 vector<S> pool;ifstream f(v[4]);string l;vector<vector<string>>in;while(getline(f,l)){stringstream ss(l);string w;vector<string>g;while(ss>>w)if((int)w.size()>=n-1&&isdigit(w[0]))g.push_back(w);if(g.size())in.push_back(g);}
 auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 int target=n*(n-1)/2+1; set<pair<int,vector<int>>> dummy; map<int,long> hist; int best=1<<30; vector<S> cur; const int CAP=60;
 auto consider=[&](S&s){ if(!ampleMissing(s)||!cdmax(s)||!conn(s))return; int z=s.o.size(); hist[z]++; sort(s.o.begin(),s.o.end());
   for(auto&x:cur)if(x.o==s.o)return;
   s.sc=score(s); static map<pair<int,int>,int> front; if(G==0){bool dom=false;for(auto&f:front)if(f.first.first<=H&&f.first.second<=z)dom=true;if(!dom){front[{H,z}]=1;printf("G0 a=%d h=%d size=%d target=%d t=%.0f :",AA,H,z,target,el());for(int r:s.o){printf(" ");for(int x:P[r])printf("%d",x);}puts("");fflush(stdout);}}
   cur.push_back(s);if((int)cur.size()>CAP){size_t w=0;for(size_t i=0;i<cur.size();i++)if(cur[i].sc>cur[w].sc||(cur[i].sc==cur[w].sc&&rng()%2))w=i;cur.erase(cur.begin()+w);} };
 if(argc_>5)LG=atof(v[5]); if(argc_>6)LH=atof(v[6]);
 double T1=T0*0.35;
 while(el()<T0){ S s; int K=1+rng()%8;
   if(cur.empty()||(el()<T1&&rng()%2)){ auto&g=in[rng()%in.size()]; int mode=rng()%3; int x=rng()%n; int fl=rng()%2; double keep=rng()%3?1:0.3+0.7*(rng()%100)/100.;
     for(auto&w:g){ if((rng()%1000)/1000.>keep)continue; vector<signed char>p;for(char ch:w)p.push_back(ch-'0'); if((int)p.size()==n-1){int z=n-1; if(mode==0)p.push_back(z);else if(mode==1)p.insert(p.begin(),z);else{int i=find(p.begin(),p.end(),x%(n-1))-p.begin();p.insert(p.begin()+i+fl,z);}}
       s.o.push_back(id[p]);}
   } else { auto&d=cur[rng()%cur.size()]; int md=rng()%3; if(md==0){int a=rng()%n,b=rng()%n;if(a==b)continue;for(int r:d.o){int f=0;for(int y:P[r]){if(y==a){f=1;break;}if(y==b)break;}if(f||rng()%4==0)s.o.push_back(r);}}
     else {double keep=0.2+0.75*(rng()%1000)/1000.;for(int r:d.o)if((rng()%1000)/1000.<keep)s.o.push_back(r);} }
   if(s.o.empty())continue; extend(s,K); consider(s);}
  sort(cur.begin(),cur.end(),[](const S&a,const S&b){return a.sc<b.sc;}); for(size_t i=0;i<cur.size();i++){printf("POOL %zu",cur[i].o.size());for(int r:cur[i].o){printf(" ");for(int x:P[r])printf("%d",x);}puts("");}
 printf("hist n=%d target=%d:",n,target);int k=0;for(auto&h:hist)if(k++<12)printf(" %d:%ld",h.first,h.second);puts("");
}
