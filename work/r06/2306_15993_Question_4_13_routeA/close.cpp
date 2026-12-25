// generators -> full domain (all orders obeying the laws of the generators)
#include "common.h"
int main(){string l;set<Dom> S;while(getline(cin,l)){Dom G=rd(l);int n=G[0].size();Laws L(n);bool ok=true;for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int c=b+1;c<n;c++){int x=lawOf(G,a,b,c);if(x<0)ok=false;else L.add(a,b,c,x);}if(!ok)continue;Enum E(L,1000,1000000);Maxl M(E.D);if(!M.maximal()){fprintf(stderr,"notmax ");continue;}S.insert(canon(E.D));}
 vector<Dom>v(S.begin(),S.end());stable_sort(v.begin(),v.end(),[](auto&a,auto&b){return a.size()<b.size();});for(auto&D:v)pr(D);}
