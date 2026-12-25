// maximal 3-intersecting families of 5-subsets of [10] containing {0,..,4}, size>=T ; histogram + invariant classes
#include <bits/stdc++.h>
using namespace std; typedef bitset<252> B; vector<unsigned>S; B Ad[252]; int T; map<int,long> H; map<string,pair<long,vector<int>>> cls; long nodes=0;
void rep(vector<int>&R){int s=R.size();H[s]++; // invariant: sorted degree seq + pair-degree seq
 int d[10]={},p[45]={};for(int x:R){int q=0;for(int i=0;i<10;i++){if(S[x]>>i&1)d[i]++;for(int j=0;j<i;j++,q++)if((S[x]>>i&1)&&(S[x]>>j&1))p[q]++;}}
 auto key=[&](bool co){vector<int>D(d,d+10),P;int q=0;for(int i=0;i<10;i++)for(int j=0;j<i;j++,q++)P.push_back(co?s-d[i]-d[j]+p[q]:p[q]);if(co)for(auto&x:D)x=s-x;sort(D.begin(),D.end());sort(P.begin(),P.end());string k;for(int x:D)k+=char(x+1);k+='|';for(int x:P)k+=char(x+1);return k;};
 string k=to_string(s)+":"+min(key(0),key(1));auto&e=cls[k];if(!e.first++)e.second=R;}
int bound(B P){int c=0;while(P.any()){c++;B Q=P;for(int v=Q._Find_first();v<252;v=Q._Find_next(v)){P[v]=0;Q&=~Ad[v];Q[v]=0;}}return c;}
void bk(vector<int>&R,B P,B X){nodes++;if(P.none()){if(X.none()&&(int)R.size()>=T)rep(R);return;}
 if((int)R.size()+(int)P.count()<T)return; if((int)R.size()+bound(P)<T)return;
 int bp=-1,bv=-1;B U=P|X;for(int v=U._Find_first();v<252;v=U._Find_next(v)){int c=(P&Ad[v]).count();if(c>bp){bp=c;bv=v;}}
 B C=P&~Ad[bv];for(int v=C._Find_first();v<252;v=C._Find_next(v)){R.push_back(v);bk(R,P&Ad[v],X&Ad[v]);R.pop_back();P[v]=0;X[v]=1;}}
int main(int c,char**a){T=atoi(a[1]);for(unsigned m=0;m<1024;m++)if(__builtin_popcount(m)==5)S.push_back(m);
 for(int i=0;i<252;i++)for(int j=0;j<252;j++)if(i!=j&&__builtin_popcount(S[i]&S[j])>=3)Ad[i][j]=1;
 vector<int>R{0};bk(R,Ad[0],B());printf("T=%d nodes %ld\n",T,nodes);for(auto&h:H)printf("size %d: %ld\n",h.first,h.second);printf("invariant classes %zu\n",cls.size());
 ofstream o("fam_"+to_string(T)+".txt");for(auto&e:cls){o<<e.second.second.size();for(int x:e.second.second)o<<" "<<S[x];o<<"\n";}
 for(auto it=cls.rbegin();it!=cls.rend()&&c>2;++it){printf("%zu x%ld deg",it->second.second.size(),it->second.first);int d[10]={};for(int x:it->second.second)for(int i=0;i<10;i++)d[i]+=S[x]>>i&1;for(int i=0;i<10;i++)printf(" %d",d[i]);puts("");}}
