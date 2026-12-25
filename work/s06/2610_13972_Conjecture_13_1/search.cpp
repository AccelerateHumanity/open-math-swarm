// maximise the minimum pairwise distance of N lines tangent to S^2. energy sum d^-p, L-BFGS, p doubling
#include <bits/stdc++.h>
using namespace std; typedef array<double,3> V;
static V cr(const V&a,const V&b){return {a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]};}
static double dt(const V&a,const V&b){return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];}
int N; typedef vector<V> F; // F: p0..pN-1,v0..vN-1
double mind(const F&x){double m=9;for(int i=0;i<N;i++)for(int j=0;j<i;j++){V c=cr(x[N+i],x[N+j]);double n=sqrt(dt(c,c));V D={x[j][0]-x[i][0],x[j][1]-x[i][1],x[j][2]-x[i][2]};double d;if(n<1e-9){V e=cr(D,x[N+i]);d=sqrt(dt(e,e));}else d=fabs(dt(D,c))/n;m=min(m,d);}return m;}
// log-sum energy: (1/p) log sum (d)^-p
double en(const F&x,double p,vector<double>&g){double M=mind(x);if(M<1e-6)return 1e9;double S=0;fill(g.begin(),g.end(),0.);
 for(int i=0;i<N;i++)for(int j=0;j<i;j++){V&pi=(V&)x[i],&pj=(V&)x[j],&vi=(V&)x[N+i],&vj=(V&)x[N+j];V c=cr(vi,vj);double n=sqrt(dt(c,c))+1e-14;V D={pj[0]-pi[0],pj[1]-pi[1],pj[2]-pi[2]};double Nn=dt(D,c),d=fabs(Nn)/n,s=Nn<0?-1:1;double w=pow(d/M,-p);S+=w;double cf=-w/d; // dE = cf * dd
  V a=cr(vj,D),b=cr(vj,c),a2=cr(D,vi),b2=cr(c,vi);V gpi,gvi,gpj,gvj;for(int k=0;k<3;k++){gpi[k]=-s*c[k]/n;gpj[k]=s*c[k]/n;gvi[k]=s*a[k]/n-d*b[k]/n/n;gvj[k]=s*a2[k]/n-d*b2[k]/n/n;}
  V t1=cr(pi,gpi),t2=cr(vi,gvi),t3=cr(pj,gpj),t4=cr(vj,gvj);for(int k=0;k<3;k++){g[3*i+k]+=cf*(t1[k]+t2[k]);g[3*j+k]+=cf*(t3[k]+t4[k]);}}
 for(auto&z:g)z/=S;return log(S)/p-log(M);}
void step(const F&x,const vector<double>&d,double t,F&y){for(int i=0;i<N;i++){V w={t*d[3*i],t*d[3*i+1],t*d[3*i+2]};double a=sqrt(dt(w,w))+1e-300;V u={w[0]/a,w[1]/a,w[2]/a};double c=cos(a),s=sin(a);for(int q:{i,N+i}){V e=cr(u,x[q]);double z=dt(u,x[q])*(1-c);for(int k=0;k<3;k++)y[q][k]=x[q][k]*c+e[k]*s+u[k]*z;}}}
int main(int c,char**v){N=atoi(v[1]);double secs=atof(v[2]);mt19937_64 r(atoi(v[3]));double show=atof(v[4]);normal_distribution<double>G;map<int,int>h;double best=0;long it=0;auto T=chrono::steady_clock::now();
 while(chrono::duration<double>(chrono::steady_clock::now()-T).count()<secs){it++;F x(2*N),y(2*N);for(int i=0;i<N;i++){V a={G(r),G(r),G(r)},b={G(r),G(r),G(r)};if(it%3==1){a[2]*=.3;b[0]*=.3;b[1]*=.3;}double n=sqrt(dt(a,a));for(auto&z:a)z/=n;double q=dt(a,b);for(int k=0;k<3;k++)b[k]-=q*a[k];n=sqrt(dt(b,b));for(auto&z:b)z/=n;x[i]=a;x[N+i]=b;}
  int n=3*N;vector<double>g(n),g2(n),d(n);
  for(double p:{4.,16.,64.,256.,1024.,8192.,65536.,1e6}){deque<vector<double>>S,Y;double e=en(x,p,g);if(e>1e8)break;int mx=p<100?150:300;
   for(int k=0;k<mx;k++){d=g;vector<double>al(S.size());for(int i=S.size()-1;i>=0;i--){double sy=0,a=0;for(int q=0;q<n;q++){sy+=S[i][q]*Y[i][q];a+=S[i][q]*d[q];}al[i]=a/sy;for(int q=0;q<n;q++)d[q]-=al[i]*Y[i][q];}
    if(S.size()){double sy=0,yy=0;auto&s=S.back(),&yv=Y.back();for(int q=0;q<n;q++){sy+=s[q]*yv[q];yy+=yv[q]*yv[q];}for(auto&z:d)z*=sy/yy;}else{for(auto&z:d)z*=0.1/p;}
    for(size_t i=0;i<S.size();i++){double sy=0,b=0;for(int q=0;q<n;q++){sy+=S[i][q]*Y[i][q];b+=Y[i][q]*d[q];}b/=sy;for(int q=0;q<n;q++)d[q]+=(al[i]-b)*S[i][q];}
    double gd=0,mxs=0;for(int q=0;q<n;q++){gd+=g[q]*d[q];mxs=max(mxs,fabs(d[q]));}if(gd<=0){S.clear();Y.clear();d=g;for(auto&z:d)z*=0.1/p;gd=0;for(int q=0;q<n;q++)gd+=g[q]*d[q];mxs=0;}
    double t=-1;if(mxs>.3)t=-.3/mxs;bool ok=0;double e2;for(int l=0;l<30;l++,t*=.4){step(x,d,t,y);e2=en(y,p,g2);if(e2<=e+1e-4*t*gd){ok=1;break;}}
    if(!ok){if(S.empty())break;S.clear();Y.clear();continue;}
    vector<double>s(n),yy(n);double sy=0;for(int q=0;q<n;q++){s[q]=t*d[q];yy[q]=g2[q]-g[q];sy+=s[q]*yy[q];}if(sy>1e-16){S.push_back(s);Y.push_back(yy);if(S.size()>12){S.pop_front();Y.pop_front();}}
    double de=e-e2;swap(x,y);swap(g,g2);e=e2;if(de<1e-9/p*10&&k>10)break;}
  }
  double m=mind(x);h[(int)floor(m*1000)]++;if(m>best+1e-7){best=m;if(m>show){printf("best %.9f it %ld\n",m,it);for(int i=0;i<N;i++)printf("L %.12f %.12f %.12f  %.12f %.12f %.12f\n",x[i][0],x[i][1],x[i][2],x[N+i][0],x[N+i][1],x[N+i][2]);}fflush(stdout);}}
 printf("N=%d starts %ld best tau %.9f omega %.9f\n",N,it,best,best/(2-best));int k=0;for(auto i=h.rbegin();i!=h.rend()&&k<25;++i,++k)printf("%.3f:%d ",i->first/1000.,i->second);puts("");}
