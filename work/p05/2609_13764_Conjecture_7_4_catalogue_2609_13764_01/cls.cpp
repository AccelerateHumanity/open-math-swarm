// classes of rho; per class: min over pi of #avoiders in class, # pi with none, fraction of the class that avoids
#include <bits/stdc++.h>
using namespace std; int n,m;
bool avoids(const int*s){for(int k=3;k<n;k++){int c=s[k];int H=1e9,Hp=-1,L=-1,Lp=-1;for(int i=k-1;i>=0;i--){int x=s[i];if(x<c){if(L<x){if(L>=0&&Hp>=0&&Lp<Hp)return false;L=x;Lp=i;}}else if(x<H){H=x;Hp=i;}}}return true;}
const int K=9;const char*nm[K]={"all","row-span (pos between value nbrs)","col-span","either per even","both per even(count)","max #both","max #row+#col","adjacent-corner count max","tree-both: bijection T1<->T2 sym"};
int main(int a,char**v){m=atoi(v[1]);n=2*m-1;vector<int>p(m);iota(p.begin(),p.end(),1);long none[K]={},tot[K]={},av[K]={};long mn[K];fill(mn,mn+K,1e9);vector<int>ex[K];
 do{vector<int>P(m+1);for(int i=0;i<m;i++)P[p[i]]=i;vector<int>r(m-1);iota(r.begin(),r.end(),1);long c[K]={};int b5=-1,b6=-1,b7=-1;long c5=0,c6=0,c7=0;long t5=0,t6=0,t7=0;
  do{int s[40];for(int i=0;i<m;i++){s[2*i]=2*p[i]-1;if(i<m-1)s[2*i+1]=2*r[i];}bool o=avoids(s);int R=0,C=0,B=0,A=0,Ei=0;
   for(int g=0;g<m-1;g++){int w=r[g];bool rr=min(P[w],P[w+1])<=g&&g<max(P[w],P[w+1]);bool cc=min(p[g],p[g+1])<=w&&w<max(p[g],p[g+1]);R+=rr;C+=cc;B+=rr&&cc;Ei+=rr||cc;A+=(P[w]==g||P[w]==g+1||P[w+1]==g||P[w+1]==g+1);}
   auto put=[&](int k){tot[k]++;if(o){av[k]++;c[k]++;}};put(0);if(R==m-1)put(1);if(C==m-1)put(2);if(Ei==m-1)put(3);if(R==m-1&&C==m-1)put(8);
   auto mx=[&](int val,int&b,long&cn,long&t){if(val>b){b=val;cn=0;t=0;}if(val==b){t++;cn+=o;}};mx(B,b5,c5,t5);mx(R+C,b6,c6,t6);mx(A,b7,c7,t7);
  }while(next_permutation(r.begin(),r.end()));
  c[5]=c5;c[6]=c6;c[7]=c7;tot[5]+=t5;tot[6]+=t6;tot[7]+=t7;av[5]+=c5;av[6]+=c6;av[7]+=c7;
  for(int k=0;k<K;k++){if(!c[k]){none[k]++;if(ex[k].empty())ex[k]=p;}mn[k]=min(mn[k],c[k]);}
 }while(next_permutation(p.begin(),p.end()));
 printf("m=%d\n",m);for(int k=0;k<K;k++){if(k==4)continue;printf("  %-36s class=%ld avoid=%ld min=%ld none=%ld ex:",nm[k],tot[k],av[k],mn[k],none[k]);for(int x:ex[k])printf(" %d",x);puts("");}}
