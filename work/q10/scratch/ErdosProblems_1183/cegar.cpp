// CEGAR: shortest-excess words vs. library; beam search adds lattices beating the current extremal word.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
struct P{u64 rev;int N,l;string desc;};vector<P> pc;struct Q{u64 rev;int N,l;};vector<Q> q;
int Emin[400],L,E,Lmax;long nodes;int b[2][400];int g[400];double t00;
double now(){return clock()/(double)CLOCKS_PER_SEC;}double dl;
static inline int ext(int*B,int t,u64 S,int lo=0){int nb=(t>lo?B[t-1]:0)+1;
  for(auto&p:q){if(p.l>t-lo)break;if(!(p.rev&~S)){int v=p.N+(t-p.l>lo?B[t-p.l-1]:0);if(v>nb)nb=v;}}return nb;}
int dfs(int t,u64 R,u64 B){if(t==L)return 1;nodes++;if(!(nodes&1023)&&now()>dl)return 2;
  for(int c=0;c<2;c++){if(t==0&&c)break;u64 r=(R<<1)|(c==0),bb=(B<<1)|(c==1);
    int v=ext(b[c],t,c?bb:r);b[c][t]=v;b[1-c][t]=t?b[1-c][t-1]:0;
    if(b[0][t]+b[1][t]-(t+1)+Emin[L-t-1]<=E){g[t]=c;int z=dfs(t+1,r,bb);if(z)return z;}}return 0;}
void build(){ // prune dominated, sort
  sort(pc.begin(),pc.end(),[](const P&x,const P&y){if(x.l!=y.l)return x.l<y.l;int p=__builtin_popcountll(x.rev),r=__builtin_popcountll(y.rev);if(p!=r)return p<r;return x.N>y.N;});
  vector<P>o;vector<vector<int>>by(64);
  for(auto&p:pc){u64 m=p.rev;int l=p.l;int B[65];
    for(int y=0;y<=l;y++){int v=y?B[y-1]:0;if(m>>y&1){int nb=v+1;for(int s=2;s<=y;s++)if(m>>(y-s)&1){u64 sub=(m>>(y-s))&((s==63)?~0ull:((2ull<<s)-1));int base=y-s?B[y-s-1]:0;for(int i:by[s])if(!(o[i].rev&~sub))nb=max(nb,base+o[i].N);}v=nb;}B[y]=v;}
    if(p.N>B[l]){by[l].push_back(o.size());o.push_back(p);}}
  pc=o;q.clear();for(auto&p:pc)q.push_back({p.rev,p.N,p.l});}
struct St{int k;vector<pair<unsigned short,short>> id;int top;double sc;unsigned short dn[16];short w[16];};
int beam(int W,int T,int Bw,int K){ // on g[0..W)
  int added=0;for(int c=0;c<2;c++)for(int x=W/3;x<W/3+26;x++)if(g[x]==c){
    int B[400];{u64 S=0;for(int t=x;t<W&&t<=x+T;t++){S=(S<<1)|(g[t]==c);if(g[t]==c)B[t]=ext(B,t,S,x);else B[t]=t>x?B[t-1]:0;}}
    vector<St> cur(1);cur[0].k=0;cur[0].id={{0,0}};cur[0].top=0;
    map<u64,int> got;
    for(int d=0;d<K;d++){vector<St> nx;unordered_set<u64> seen;
      for(auto&s:cur){for(auto&D:s.id){unsigned short dd=D.first;
        // elements added with later downset must respect order: fine
        for(int w=1;w+s.top<=T;w++){bool ok=1;int add=0;for(auto&I:s.id)if(!(dd&~I.first)){int z=x+I.second+w;if(z>=W||g[z]!=c){ok=0;break;}add++;}
          if(!ok)continue;St n;n.k=d+1;n.id=s.id;for(auto&I:s.id)if(!(dd&~I.first))n.id.push_back({(unsigned short)(I.first|1<<d),(short)(I.second+w)});
          n.top=s.top+w;vector<short>z;for(auto&I:n.id)z.push_back(I.second);sort(z.begin(),z.end());u64 h=1469598103934665603ull;for(short v:z)h=(h^v)*1099511628211ull;if(!seen.insert(h).second)continue;
          memcpy(n.dn,s.dn,sizeof n.dn);memcpy(n.w,s.w,sizeof n.w);n.dn[d]=dd;n.w[d]=w;
          int N=n.id.size();n.sc=N-B[x+n.top]+1e-3*(h%1000)/1000.;
          if(N>B[x+n.top]){u64 m=0;for(short v:z)m|=1ull<<(n.top-v);if(!got.count(m)||got[m]<N){got[m]=N;string de;for(int i=0;i<=d;i++)de+=" "+to_string(n.dn[i])+":"+to_string(n.w[i]);
              pc.push_back({m,N,n.top,de});added++;
              // dual (complement) lattice: reversed sizes; poset order reversed
              u64 r=0;for(short v:z)r|=1ull<<v;string e;for(int i=d;i>=0;i--){int up=0;for(int j=0;j<=d;j++)if(n.dn[j]>>i&1)up|=1<<(d-j);e+=" "+to_string(up)+":"+to_string(n.w[i]);}
              pc.push_back({r,N,n.top,e});}}
          nx.push_back(move(n));}}}
      if((int)nx.size()>Bw){nth_element(nx.begin(),nx.begin()+Bw,nx.end(),[](const St&a,const St&b){return a.sc>b.sc;});nx.resize(Bw);}
      cur.swap(nx);if(cur.empty())break;}
  }return added;}
int main(int a,char**v){ifstream f(v[1]);double lim=atof(v[2]);Lmax=atoi(v[3]);int Tm=atoi(v[4]),Bw=atoi(v[5]),K=atoi(v[6]);string s;
  while(getline(f,s)){stringstream z(s);int l,N,k;u64 m;z>>l>>m>>N>>k;if(l>26)continue;string d;getline(z,d);u64 r=0;for(int i=0;i<=l;i++)if(m>>i&1)r|=1ull<<(l-i);pc.push_back({r,N,l,d});}
  build();
  for(int it=0;now()<lim;it++){bool to=0;double t1=now();dl=min(lim,t1+400);
    for(L=1;L<=Lmax;L++){E=max(Emin[L],Emin[L-1]);for(int j=1;j<L;j++)E=max(E,Emin[j]+Emin[L-j]);int z;nodes=0;while(!(z=dfs(0,0,0)))E++;if(z==2){to=1;Emin[L]=E;break;}Emin[L]=E;}
    if(to){L--;/* word from last success is overwritten: rerun */double br=0;int bl=0;for(int j=1;j<=L+1;j++)if((double)Emin[j]/j>br){br=(double)Emin[j]/j;bl=j;}
      printf("it %d TIMEOUT at L=%d E>=%d lib=%zu best ratio 1+%d/%d=%.5f t=%.0f\n",it,L+1,Emin[L+1],q.size(),Emin[bl],bl,1+br,now());fflush(stdout);
      Lmax=max(L-8,60);continue;}
    double br=0;int bl=0;for(int j=1;j<=Lmax;j++)if((double)Emin[j]/j>br){br=(double)Emin[j]/j;bl=j;}
    printf("it %d lib=%zu Emin[%d]=%d best 1+%d/%d=%.5f t=%.0f search %.1f ",it,q.size(),Lmax,Emin[Lmax],Emin[bl],bl,1+br,now(),now()-t1);for(int i=0;i<Lmax;i++)putchar(g[i]?'B':'R');puts("");fflush(stdout);
    ofstream o("lib_cur.txt");for(auto&p:pc){u64 m=0;for(int i=0;i<=p.l;i++)if(p.rev>>i&1)m|=1ull<<(p.l-i);o<<p.l<<" "<<m<<" "<<p.N<<" "<<p.desc<<"\n";}o<<"E";for(int j=0;j<=Lmax;j++)o<<" "<<Emin[j];o<<"\n";o.close();
    int ad=beam(Lmax,Tm,Bw,K);printf("  beam added %d t=%.0f\n",ad,now());if(!ad){puts("no improvement");break;}build();}
}
