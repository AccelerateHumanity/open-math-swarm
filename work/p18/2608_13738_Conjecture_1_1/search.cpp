// maximise S/D, S=min_{i<=j}|p_i+p_j|, D=d(P), subject to 0 in conv P  (conjecture <=> S<=D)
#include <bits/stdc++.h>
using namespace std; typedef double d; struct V{d x,y;}; 
d cr(V a,V b,V c){return (b.x-a.x)*(c.y-a.y)-(b.y-a.y)*(c.x-a.x);}
int n; 
vector<V> hull(vector<V> p){sort(p.begin(),p.end(),[](V a,V b){return a.x<b.x||(a.x==b.x&&a.y<b.y);});int m=p.size(),k=0;vector<V>h(2*m);
 for(int i=0;i<m;i++){while(k>=2&&cr(h[k-2],h[k-1],p[i])<=0)k--;h[k++]=p[i];}
 for(int i=m-2,t=k+1;i>=0;i--){while(k>=t&&cr(h[k-2],h[k-1],p[i])<=0)k--;h[k++]=p[i];}h.resize(k-1);return h;}
bool in(V q,const vector<V>&h,d e=1e-12){int m=h.size();for(int i=0;i<m;i++)if(cr(h[i],h[(i+1)%m],q)<-e)return false;return true;}
d D(const vector<V>&p,const vector<V>&h){d D=0;auto test=[&](V q){d m=1e18;for(auto&a:p){d t=(a.x-q.x)*(a.x-q.x)+(a.y-q.y)*(a.y-q.y);if(t<m){m=t;if(m<=D)return;}}D=max(D,m);};
 int m=h.size();
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){V a=p[i],b=p[j];V u={b.x-a.x,b.y-a.y};d c=(b.x*b.x+b.y*b.y-a.x*a.x-a.y*a.y)/2;
  for(int k=0;k<m;k++){V s=h[k],t=h[(k+1)%m];V w={t.x-s.x,t.y-s.y};d den=u.x*w.x+u.y*w.y;if(fabs(den)<1e-14)continue;d l=(c-u.x*s.x-u.y*s.y)/den;if(l>=0&&l<=1)test({s.x+l*w.x,s.y+l*w.y});}
  for(int k=j+1;k<n;k++){V e=p[k];V v={e.x-a.x,e.y-a.y};d c2=(e.x*e.x+e.y*e.y-a.x*a.x-a.y*a.y)/2;d det=u.x*v.y-u.y*v.x;if(fabs(det)<1e-12)continue;V q={(c*v.y-c2*u.y)/det,(u.x*c2-v.x*c)/det};if(in(q,h))test(q);}}
 return sqrt(D);}
d F(const vector<V>&p){auto h=hull(p);if(h.size()<3||!in({0,0},h,0))return -1;d S=1e18;for(int i=0;i<n;i++)for(int j=i;j<n;j++)S=min(S,hypot(p[i].x+p[j].x,p[i].y+p[j].y));return S/D(p,h);}
int main(int c,char**v){n=atoi(v[1]);d T=atof(v[2]);mt19937_64 g(atoi(v[3]));normal_distribution<d>N;uniform_real_distribution<d>U;auto t0=chrono::steady_clock::now();d best=0;long rs=0;map<int,long>hist;
 while(chrono::duration<d>(chrono::steady_clock::now()-t0).count()<T){vector<V>p(n);d f;do{for(auto&a:p)a={N(g),N(g)};f=F(p);}while(f<0);
  d s=.5;int fail=0;while(s>1e-7){auto q=p;if(U(g)<.6){int i=g()%n;q[i].x+=s*N(g);q[i].y+=s*N(g);}else for(auto&a:q){a.x+=s*N(g);a.y+=s*N(g);}d e=F(q);if(e>f){p=q;f=e;fail=0;s=min(.5,s*1.3);}else if(++fail>25){s*=.75;fail=0;}}
  rs++;hist[(int)floor(f*50+1e-6)]++;if(f>best+1e-9){best=f;printf("%d rs %ld best %.9f :",n,rs,f);for(auto&a:p)printf(" (%.4f,%.4f)",a.x,a.y);puts("");fflush(stdout);}}
 printf("n=%d restarts %ld\n",n,rs);for(auto&k:hist)printf("%.2f:%ld ",k.first/50.,k.second);puts("");}
