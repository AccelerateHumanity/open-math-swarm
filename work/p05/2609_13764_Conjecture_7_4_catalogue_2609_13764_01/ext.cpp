// appending a last odd value c to a solved instance: minimal number of earlier evens that must be moved, over all solutions/all c
#include <bits/stdc++.h>
using namespace std;
bool avoids(const int*s,int n){for(int k=3;k<n;k++){int c=s[k];int H=1e9,Hp=-1,L=-1,Lp=-1;for(int i=k-1;i>=0;i--){int x=s[i];if(x<c){if(L<x){if(L>=0&&Hp>=0&&Lp<Hp)return false;L=x;Lp=i;}}else if(x<H){H=x;Hp=i;}}}return true;}
void sols(const vector<int>&p,vector<vector<int>>&S){int m=p.size();S.clear();vector<int>r(m-1);iota(r.begin(),r.end(),1);int s[40];do{for(int i=0;i<m;i++){s[2*i]=2*p[i]-1;if(i<m-1)s[2*i+1]=2*r[i];}if(avoids(s,2*m-1))S.push_back(r);}while(next_permutation(r.begin(),r.end()));}
int main(int a,char**v){int m=atoi(v[1]);vector<int>q(m-1);iota(q.begin(),q.end(),1);map<int,long>H,Hb;vector<vector<int>>S,T;long shown=0;
 int minsol=1e9;
 do{sols(q,S);minsol=min(minsol,(int)S.size());
  for(int c=1;c<=m;c++){vector<int>p;for(int x:q)p.push_back(x>=c?x+1:x);p.push_back(c);sols(p,T);int best=1e9;
   for(auto&r:S){int mn=1e9;for(auto&t:T){int d=0;for(int g=0;g<m-2;g++){int o=r[g];// old row o lies between old odd o and o+1; new odd c inserted
        bool ok; if(o<c-1) ok=t[g]==o; else if(o==c-1) ok=(t[g]==c-1||t[g]==c); else ok=t[g]==o+1; d+=!ok;}mn=min(mn,d);}
     H[mn]++;best=min(best,mn);if(mn>=4&&shown<4){shown++;printf("dist %d pi'=",mn);for(int x:q)printf("%d ",x);printf(" rho'=");for(int x:r)printf("%d ",x);printf(" c=%d\n",c);}}
   Hb[best]++;}
 }while(next_permutation(q.begin(),q.end()));
 printf("m=%d min #solutions at m-1: %d\n all solutions:",m,minsol);for(auto&k:H)printf(" %d:%ld",k.first,k.second);printf("\n best solution per (pi',c):");for(auto&k:Hb)printf(" %d:%ld",k.first,k.second);puts("");}
