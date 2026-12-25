// random Z_m-invariant K4-free graphs: some orbits of length m, some fixed points; ES over orbit weights
// inner minimum is heuristic (multi-start pair moves) => values are UPPER bounds for D of the graph.
#include <bits/stdc++.h>
using namespace std; typedef double R; mt19937_64 rng;
R U(){return uniform_real_distribution<R>(0,1)(rng);} R N(){return normal_distribution<R>(0,1)(rng);}
int k; vector<vector<char>>a; vector<int>orb;
R F(const vector<R>&w,int starts,R cutoff){ R best=1; vector<R>x(k),g(k),d(k); R qw=0;
  for(int i=0;i<k;i++){d[i]=0;for(int j=0;j<k;j++)if(a[i][j])d[i]+=w[j];qw+=d[i]*w[i]/2;}
  vector<int>p(k); iota(p.begin(),p.end(),0);
  for(int s=0;s<starts;s++){ shuffle(p.begin(),p.end(),rng);
    if(s%2){ // cluster start: random directional order by adjacency to a random vertex
      int v=rng()%k; stable_sort(p.begin(),p.end(),[&](int i,int j){return a[v][i]<a[v][j];}); }
    R r=.5; for(int i:p){x[i]=min(w[i],r);r-=x[i];}
    R q=0,dx=0; for(int i=0;i<k;i++){g[i]=0;for(int j=0;j<k;j++)if(a[i][j])g[i]+=x[j];} for(int i=0;i<k;i++){q+=g[i]*x[i]/2;dx+=d[i]*x[i];}
    R cur=q+max(0.,qw-dx);
    for(int it=0;it<60;it++){ bool im=false;
      for(int ii=0;ii<k;ii++)for(int j=0;j<k;j++){int i=p[ii]; if(i==j)continue; R h=min(w[i]-x[i],x[j]); if(h<1e-12)continue;
        R B=g[i]-g[j],A=a[i][j]?-1:0,E=d[i]-d[j]; R c=qw-dx;
        auto val=[&](R t){return q+B*t+A*t*t+max(0.,c-E*t);};
        R bt=0,bv=cur-1e-11; auto tr=[&](R t){ if(t>0&&t<=h){R v=val(t);if(v<bv){bv=v;bt=t;}}}; tr(h); if(fabs(E)>1e-12)tr(c/E);
        if(bt>0){ q+=B*bt+A*bt*bt; dx+=E*bt; x[i]+=bt;x[j]-=bt; for(int t=0;t<k;t++){if(a[i][t])g[t]+=bt;if(a[j][t])g[t]-=bt;} cur=q+max(0.,qw-dx); im=true; } }
      if(!im)break; }
    best=min(best,cur); if(best<cutoff)return best; }
  return best;}
int main(int c,char**v){ rng.seed(atoi(v[1])); R T=atof(v[2]); auto t0=time(0); long runs=0; R G=0; map<int,int>hist;
  map<string,R> top;
  while(time(0)-t0<T){ int m=5+rng()%13; int L=1+rng()%3,f=rng()%4; if(m*L>34)L=1; if(L==1&&!f)f=1; k=m*L+f;
    a.assign(k,vector<char>(k,0)); orb.assign(k,0); for(int i=0;i<k;i++)orb[i]=i<m*L?i/m:L+(i-m*L);
    // edge orbits
    vector<vector<pair<int,int>>>E;
    for(int A=0;A<L;A++)for(int B=A;B<L;B++)for(int s=(A==B);s<(A==B?m/2+1:m);s++){vector<pair<int,int>>e;for(int i=0;i<m;i++)e.push_back({A*m+i,B*m+(i+s)%m});E.push_back(e);}
    for(int z=0;z<f;z++){for(int A=0;A<L;A++){vector<pair<int,int>>e;for(int i=0;i<m;i++)e.push_back({m*L+z,A*m+i});E.push_back(e);}for(int y=0;y<z;y++)E.push_back({{m*L+z,m*L+y}});}
    shuffle(E.begin(),E.end(),rng); if(f&&U()<.6)stable_partition(E.begin(),E.end(),[&](auto&e){return max(e[0].first,e[0].second)>=m*L;});
    vector<string>desc; for(auto&e:E){ for(auto[x,y]:e)a[x][y]=a[y][x]=1; auto[u,w]=e[0]; bool bad=false; // check all K4 through e[0]
        for(int i=0;i<k&&!bad;i++)if(a[u][i]&&a[w][i])for(int j=i+1;j<k;j++)if(a[u][j]&&a[w][j]&&a[i][j]){bad=true;break;}
        if(bad)for(auto[x,y]:e)a[x][y]=a[y][x]=0; else desc.push_back(to_string(u)+"-"+to_string(w)); }
    int O=L+f; vector<R>ow(O); auto exp=[&](vector<R>&o){vector<R>w(k);R s=0;for(int i=0;i<k;i++){w[i]=o[orb[i]]/(orb[i]<L?m:1);s+=w[i];}for(auto&y:w)y/=s;return w;};
    R f0=0; vector<R>o; for(int t=0;t<12;t++){vector<R>q(O);for(auto&y:q)y=-log(U());R g=F(exp(q),12,f0);if(g>f0){f0=g;o=q;}}
    R sg=.3; int fail=0,itn=0; while(fail<60&&itn++<250){auto q=o;for(auto&y:q)y*=::exp(sg*N()*pow(U(),2)*1.5);R g=F(exp(q),20,f0);if(g>f0+1e-9){fail=0;f0=g;o=q;}else fail++; if(fail==30){sg*=.3; f0=F(exp(o),200,0); } if(f0<.05)break;}
    f0=F(exp(o),1500,0); 
    runs++; hist[(int)(f0*1e3)]++; if(f0>G+1e-6||f0>.065405){G=max(G,f0);printf("m=%d L=%d f=%d val %.8f run %ld w:",m,L,f,f0,runs);R s=0;for(R y:o)s+=y;for(R y:o)printf(" %.4f",y/s);printf(" | ");for(auto&d:desc)printf("%s ",d.c_str());puts("");fflush(stdout);} }
  printf("runs %ld hist(1e-3):",runs);for(auto&x:hist)printf(" %d:%d",x.first,x.second);puts("");}
