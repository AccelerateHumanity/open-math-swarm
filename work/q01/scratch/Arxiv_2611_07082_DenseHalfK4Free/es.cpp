// maximise over weighted reduced K4-free graphs (w: part sizes, p: densities)
// F = min_x max(q(x), q(w-x)), sum x = 1/2.  Equivalent: min q(x) s.t. d.x >= q(w).
#include <bits/stdc++.h>
using namespace std; typedef double R; mt19937_64 rng;
R U(){return uniform_real_distribution<R>(0,1)(rng);} R N(){return normal_distribution<R>(0,1)(rng);}
const int M=12; int k;
struct S{ bool a[M][M]; R w[M],p[M][M]; };
bool k4free(const S&s,int u,int v){ // would edge uv create K4
  for(int i=0;i<k;i++) if(s.a[u][i]&&s.a[v][i]) for(int j=i+1;j<k;j++) if(s.a[u][j]&&s.a[v][j]&&s.a[i][j]) return false; return true;}
void maximalise(S&s){ vector<pair<int,int>>e; for(int i=0;i<k;i++)for(int j=i+1;j<k;j++)if(!s.a[i][j])e.push_back({i,j}); shuffle(e.begin(),e.end(),rng);
  for(auto [u,v]:e) if(k4free(s,u,v)){s.a[u][v]=s.a[v][u]=1; s.p[u][v]=s.p[v][u]=1;}}
R bestx[M];
R F(const S&s,R cutoff=-1){ static R Q[M][M]; R W=0; for(int i=0;i<k;i++)W+=s.w[i];
  R w[M]; for(int i=0;i<k;i++)w[i]=s.w[i]/W;
  for(int i=0;i<k;i++)for(int j=0;j<k;j++)Q[i][j]=s.a[i][j]?s.p[i][j]:0;
  R d[M],qw=0; for(int i=0;i<k;i++){d[i]=0;for(int j=0;j<k;j++)d[i]+=Q[i][j]*w[j]; qw+=d[i]*w[i]/2;}
  int T=1<<k; static R sz[1<<M],ds[1<<M],q[1<<M]; static R g[1<<M][M];
  sz[0]=ds[0]=q[0]=0; for(int i=0;i<k;i++)g[0][i]=0;
  for(int m=1;m<T;m++){int b=__builtin_ctz(m),o=m&(m-1); sz[m]=sz[o]+w[b]; ds[m]=ds[o]+d[b]*w[b]; q[m]=q[o]+g[o][b]*w[b]; for(int i=0;i<k;i++)g[m][i]=g[o][i]+Q[b][i]*w[b];}
  R best=1; const R e=1e-12;
  for(int m=0;m<T;m++){ if(sz[m]>0.5+e) continue; R r=0.5-sz[m];
    for(int i=0;i<k;i++) if(!(m>>i&1)&&w[i]>=r-e){ // one fractional
      if(ds[m]+d[i]*r>=qw-e){R v=q[m]+g[m][i]*r; if(v<best){best=v;for(int t=0;t<k;t++)bestx[t]=(m>>t&1)?w[t]:0;bestx[i]=r;}}
    }
    R c=qw-ds[m];
    // three free (l may sit at 0 or w[l], which covers pairs): active constraint
    for(int i=0;i<k;i++)if(!(m>>i&1))for(int j=i+1;j<k;j++)if(!(m>>j&1)){ R D=d[i]-d[j]; if(fabs(D)<1e-9)continue;
      if(r<=w[i]+w[j]+1e-9){ R a=(c-d[j]*r)/D,b=r-a; if(a>=-e&&a<=w[i]+e&&b>=-e&&b<=w[j]+e){R v=q[m]+g[m][i]*a+g[m][j]*b+Q[i][j]*a*b; if(v<best){best=v;for(int t=0;t<k;t++)bestx[t]=(m>>t&1)?w[t]:0;bestx[i]=a;bestx[j]=b;}}}
      for(int l=j+1;l<k;l++)if(!(m>>l&1)){ // a=a0+a1 t, b=b0+b1 t, z=t
        R a0=(c-d[j]*r)/D,a1=(d[j]-d[l])/D,b0=r-a0,b1=-1-a1; R lo=0,hi=w[l];
        auto cl=[&](R u0,R u1,R wm){ if(fabs(u1)<1e-12){if(u0<-e||u0>wm+e)hi=-1;return;} R x=-u0/u1,y=(wm-u0)/u1; if(x>y)swap(x,y); lo=max(lo,x);hi=min(hi,y);};
        cl(a0,a1,w[i]);cl(b0,b1,w[j]); if(hi<lo)continue;
        R A=Q[i][j]*a1*b1+Q[i][l]*a1+Q[j][l]*b1; if(A<=0)continue;
        R B=g[m][i]*a1+g[m][j]*b1+g[m][l]+Q[i][j]*(a0*b1+a1*b0)+Q[i][l]*a0+Q[j][l]*b0;
        R t=-B/(2*A); if(t<=lo||t>=hi)continue; R v=q[m]+g[m][i]*a0+g[m][j]*b0+Q[i][j]*a0*b0+B*t+A*t*t;
        if(v<best){best=v;for(int u=0;u<k;u++)bestx[u]=(m>>u&1)?w[u]:0;bestx[i]=a0+a1*t;bestx[j]=b0+b1*t;bestx[l]=t;}
      }}
    if(best<cutoff)return best;
  }
  return best;}
int main(int c,char**v){ k=atoi(v[1]); rng.seed(atoi(v[2])); double T=atof(v[3]); int dens=atoi(v[4]); auto t0=time(0);
  { int kk=k;k=6;S s{};s.w[5]=32./57;for(int i=0;i<5;i++){s.w[i]=5./57;s.a[i][5]=s.a[5][i]=1;s.p[i][5]=s.p[5][i]=1;int j=(i+1)%5;s.a[i][j]=s.a[j][i]=1;s.p[i][j]=s.p[j][i]=1;} printf("check %.9f target %.9f\n",F(s),425./6498);k=kk;}
  R G=0; map<int,int>hist; int runs=0;
  while(time(0)-t0<T){ S s{}; for(int i=0;i<k;i++){s.w[i]=0.3+U();for(int j=0;j<k;j++)s.p[i][j]=1;}
    if(U()<.3){for(int i=1;i<k;i++)if(U()<.8)s.a[0][i]=s.a[i][0]=1; for(int i=1;i<k;i++)for(int j=1;j<k;j++)if(s.a[0][i]&&0)break;}
    maximalise(s); R f=F(s); R sg=.3; int fail=0;
    while(fail<2500&&time(0)-t0<T){ S n=s; R u=U(); 
      if(u<.12){ int i=rng()%k,j=rng()%k; if(i==j)continue; if(n.a[i][j]){n.a[i][j]=n.a[j][i]=0;} else { n.a[i][j]=n.a[j][i]=0; // force edge, remove conflicts
           while(!k4free(n,i,j)){ vector<int>cm;for(int t=0;t<k;t++)if(n.a[i][t]&&n.a[j][t])cm.push_back(t); vector<array<int,2>>ch; for(int x:cm)for(int y:cm)if(x<y&&n.a[x][y]){ch.push_back({x,y});ch.push_back({i,x});ch.push_back({j,x});ch.push_back({i,y});ch.push_back({j,y});} auto z=ch[rng()%ch.size()]; n.a[z[0]][z[1]]=n.a[z[1]][z[0]]=0;} n.a[i][j]=n.a[j][i]=1;n.p[i][j]=n.p[j][i]=1;} maximalise(n);}
      else if(u<.17){ int i=rng()%k,j=rng()%k; if(i==j||0)continue; for(int t=0;t<k;t++){n.a[i][t]=n.a[t][i]=n.a[j][t]&&t!=i;n.p[i][t]=n.p[t][i]=n.p[j][t];} n.a[i][i]=0; n.w[i]=n.w[j]=n.w[j]/2; maximalise(n);}
      else { R h=sg*pow(10,-3*U()); if(dens&&U()<.4){int i=rng()%k,j=rng()%k; if(!n.a[i][j])continue; n.p[i][j]=n.p[j][i]=min(1.,max(0.,n.p[i][j]+h*N()));} else { int q=1+rng()%3; if(U()<.3)q=k; while(q--){int i=rng()%k; n.w[i]=max(1e-9,n.w[i]*(1+h*N())+(U()<.1?h*.1*U():0));}}}
      R W=0;for(int i=0;i<k;i++)W+=n.w[i];for(int i=0;i<k;i++)n.w[i]/=W;
      R g=F(n,f-1e-15); if(g>=f){ if(g>f+1e-8)fail=0; else fail++; s=n;f=g;} else fail++; }
    runs++; hist[(int)(f*1e4)]++;
    if(f>G+1e-7){G=f;printf("k=%d best %.9f run %d\n w:",k,f,runs);for(int i=0;i<k;i++)printf(" %.5f",s.w[i]);puts("");for(int i=0;i<k;i++)for(int j=i+1;j<k;j++)if(s.a[i][j])printf(" %d%d:%.3f",i,j,s.p[i][j]);puts("");fflush(stdout);} }
  printf("k=%d dens=%d runs %d hist(1e-4 bins):",k,dens,runs);for(auto&x:hist)printf(" %d:%d",x.first,x.second);puts("");}
