// For each pi and each position i: does EVERY solution of pi\i extend by a corner insertion? fraction?
#include <bits/stdc++.h>
using namespace std;typedef vector<int>V;
bool avoids(const int*s,int n){for(int k=3;k<n;k++){int c=s[k];int H=1e9,Hp=-1,L=-1,Lp=-1;for(int i=k-1;i>=0;i--){int x=s[i];if(x<c){if(L<x){if(L>=0&&Hp>=0&&Lp<Hp)return false;L=x;Lp=i;}}else if(x<H){H=x;Hp=i;}}}return true;}
map<V,vector<V>> SS;
const vector<V>& sols(const V&p){auto it=SS.find(p);if(it!=SS.end())return it->second;int m=p.size();vector<V>S;V r(m-1);iota(r.begin(),r.end(),1);int s[40];do{for(int i=0;i<m;i++){s[2*i]=2*p[i]-1;if(i<m-1)s[2*i+1]=2*r[i];}if(avoids(s,2*m-1))S.push_back(r);}while(next_permutation(r.begin(),r.end()));return SS[p]=S;}
// insert x at index i, value v into (q,r); cs: column side of new even (0 left,1 right), rs (0 below,1 above)
bool ins(const V&q,const V&r,int i,int v,int cs,int rs,V&t){int m=q.size()+1; int col=cs?i:i-1; int row=rs?v:v-1; if(col<0||col>=m-1||row<1||row>m-1)return false; t.assign(m-1,0);t[col]=row;
 for(int g=0;g<m-2;g++){int G; if(g<i-1)G=g;else if(g>i-1)G=g+1;else G=cs?i-1:i; int w=r[g],W; if(w<v-1)W=w;else if(w>v-1)W=w+1;else W=rs?v-1:v; t[G]=W;}
 return true;}
int main(int a,char**vv){int m=atoi(vv[1]);V p(m);iota(p.begin(),p.end(),1);long N=0,ok=0;map<string,long>rule;V firstbad;long nb=0;double worst=1;vector<long>posok(m,0),valok(m,0);
 do{ {bool dec=false;int mx=0,mn=99;for(int j=0;j<m-1;j++){mx=max(mx,p[j]);mn=min(mn,p[j]);if(mx==j+1||mn==m-j)dec=true;} if(dec)continue;} N++;string us;bool any=false;double best=0;for(int i=0;i<m;i++){int v=p[i];V q;for(int j=0;j<m;j++)if(j!=i)q.push_back(p[j]>v?p[j]-1:p[j]);const auto&S=sols(q);long c=0;for(auto&r:S){bool e=false;for(int k=0;k<4&&!e;k++){V t;if(!ins(q,r,i,v,k&1,k>>1,t))continue;int s[40];for(int j=0;j<m;j++){s[2*j]=2*p[j]-1;if(j<m-1)s[2*j+1]=2*t[j];}e=avoids(s,2*m-1);}c+=e;}
   if(c==(long)S.size()){any=true;us+=to_string(i+1)+",";posok[i]++;valok[v-1]++;}best=max(best,(double)c/S.size());}
  ok+=any; if(m<=6||(m==7&&N%40==0)){for(int x:p)printf("%d ",x);printf(" universal positions: %s\n",us.c_str());}if(!any){worst=min(worst,best);if(nb++<5){printf("  no universal position: ");for(int x:p)printf("%d ",x);printf(" best fraction %.3f\n",best);}}
 }while(next_permutation(p.begin(),p.end()));
 printf("m=%d pi=%ld with a universal insertion position=%ld worst best-fraction %.3f\n pos ok:",m,N,ok,worst);for(long x:posok)printf(" %ld",x);printf("\n val ok:");for(long x:valok)printf(" %ld",x);puts("");}
