// Monte Carlo: run the threshold algorithm "select iff the potential decreases" on a real stream and compare with
// the Bellman value; checks the probabilistic model independently of the recursion's derivation.
#include <bits/stdc++.h>
using namespace std; typedef double D;
D F(D g,D p,D q){ D s=sqrt(p),t=sqrt(q),m=sqrt(g); if(m<=s+t) return 0; D r=sqrt((m-s-t)*(m+s+t)*(m-s+t)*(m+s-t));
  D v=r; if(p>0) v-=2*p*log((g+p-q+r)/(2*m*s)); if(q>0) v-=2*q*log((g+q-p+r)/(2*m*t)); return v;}
D G(D p,D q){ D l=0,h=4*p+4*q+2; for(int i=0;i<60;i++){D m=(l+h)/2;(F(m,p,q)<1?l:h)=m;} return h;}
D val(const vector<int>&w){ if(w.empty())return 0; vector<int>L,R; for(size_t i=1;i<w.size();i++)(w[i]<w[0]?L:R).push_back(w[i]); return G(val(L),val(R));}
int main(){ mt19937_64 R(7); uniform_real_distribution<D> U(0,1);
 for(vector<int> s:vector<vector<int>>{{1},{2,1},{2,1,3},{1,2,3},{2,1,4,3},{3,1,4,2},{4,2,6,1,5,3,8,7},{2,1,4,3,6,5,8,7}}){
  int k=s.size(); vector<D> p(k),q(k),g(k); vector<int> lo(k),hi(k);
  for(int j=0;j<k;j++){ lo[j]=0;hi[j]=k+1; for(int i=0;i<j;i++){ if(s[i]<s[j])lo[j]=max(lo[j],s[i]); else hi[j]=min(hi[j],s[i]);}
    vector<int> L,H; for(int i=j+1;i<k;i++) if(s[i]>lo[j]&&s[i]<hi[j]) (s[i]<s[j]?L:H).push_back(s[i]); p[j]=val(L);q[j]=val(H);g[j]=G(p[j],q[j]);}
  D sm=0,s2=0; int M=1000000; for(int r=0;r<M;r++){ vector<D> x(k+2,0); x[k+1]=1; long t=0; for(int j=0;j<k;j++) for(;;){ t++; D z=U(R),l=x[lo[j]],h=x[hi[j]];
      if(z>l&&z<h&&g[j]/(h-l)-p[j]/(z-l)-q[j]/(h-z)>0){x[s[j]]=z;break;} }
    sm+=t; s2+=(D)t*t;} D m=sm/M; for(int v:s)printf("%d",v); printf(": simulated %.4f +- %.4f, recursion %.4f\n",m,sqrt((s2/M-m*m)/M),val(s)); } }
