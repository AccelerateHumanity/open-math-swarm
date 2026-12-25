// Conj 4.4 of 2611.27685: random segment sequences, exhaustive over irreducible trees with k edges and length assignments.
#include <bits/stdc++.h>
using namespace std; mt19937 rng(1);
int k; vector<vector<pair<int,int>>> trees; // edge lists; tree on k+1 nodes no degree 2
string canon(vector<vector<int>>&g){int n=g.size();string best;function<string(int,int)>f=[&](int v,int p){vector<string>c;for(int w:g[v])if(w!=p)c.push_back(f(w,v));sort(c.begin(),c.end());string s="(";for(auto&x:c)s+=x;return s+")";};for(int r=0;r<n;r++){string s=f(r,-1);if(s>best)best=s;}return best;}
int main(int c,char**v){k=atoi(v[1]);double secs=atof(v[2]);int M=atoi(v[3]);rng.seed(atoi(v[4]));
 // grow all trees
 vector<vector<vector<int>>> cur={{{1},{0}}};for(int e=2;e<=k;e++){set<string>S;vector<vector<vector<int>>>nx;for(auto&g:cur)for(int i=0;i<(int)g.size();i++){auto h=g;h.push_back({i});h[i].push_back(h.size()-1);string s=canon(h);if(S.insert(s).second)nx.push_back(h);}cur=nx;}
 struct T{vector<pair<int,int>>E;int nb;vector<vector<int>>adj;};vector<T>ts;
 for(auto&g:cur){bool ok=true;int nb=0;for(auto&a:g){if(a.size()==2)ok=false;if(a.size()>2)nb++;}if(!ok)continue;T t;t.nb=nb;t.adj=g;for(int i=0;i<=k;i++)for(int j:g[i])if(i<j)t.E.push_back({i,j});ts.push_back(t);}
 fprintf(stderr,"k=%d trees %zu\n",k,ts.size());auto t0=clock();long nD=0;int ties=0;double bestgap=1e18;
 while((clock()-t0)/1e6<secs){vector<int>L(k);int style=rng()%4;for(int i=0;i<k;i++){int m=M;if(style==1)m=i<2?M*3:3;if(style==2)m=i<3?M*2:2+rng()%3;if(style==3)m=(rng()%2)?M*2:2;L[i]=1+rng()%m;}
  sort(L.begin(),L.end());map<int,long>best;map<int,vector<int>>arg;long n=1;for(int x:L)n+=x;
  for(auto&t:ts){auto P=L;do{
    // canonical: equal-parent leaves ordered to prune
    bool skip=false;{static int last[20];for(int i=0;i<=k;i++)last[i]=-1;for(int e=0;e<k&&!skip;e++){int a=t.E[e].first,b=t.E[e].second;int lf=t.adj[b].size()==1?a:(t.adj[a].size()==1?b:-1);if(lf>=0){if(last[lf]>P[e])skip=true;last[lf]=P[e];}}}
    if(skip)continue;
    long W[20];memset(W,0,sizeof W);long sz[20],D[20];int par[20],pe[20],ord[20],o=0;
    map<int,int> dummy;static vector<pair<int,int>> ad[20];for(int i=0;i<=k;i++)ad[i].clear();for(int e=0;e<k;e++){ad[t.E[e].first].push_back({t.E[e].second,P[e]});ad[t.E[e].second].push_back({t.E[e].first,P[e]});}
    par[0]=-1;ord[o++]=0;for(int i=0;i<o;i++){int x=ord[i];for(auto&q:ad[x])if(q.first!=par[x]){par[q.first]=x;pe[q.first]=q.second;ord[o++]=q.first;}}
    for(int i=0;i<=k;i++){sz[i]=1;D[i]=0;}for(int i=k;i>0;i--){int x=ord[i],p=par[x];long l=pe[x];D[p]+=D[x]+sz[x]*l+l*(l-1)/2;sz[p]+=sz[x]+l-1;}
    long mx=D[0];long full[20];full[0]=D[0];for(int i=1;i<=k;i++){int x=ord[i],p=par[x];long l=pe[x];full[x]=full[p]+l*(n-2*sz[x]-(l-1));mx=max(mx,full[x]);}
    int b=min(t.nb,3);if(!best.count(b)||mx<best[b]){best[b]=mx;arg[b]=P;}
  }while(next_permutation(P.begin(),P.end()));}
  nD++;long two=1e18;for(int b=0;b<3;b++)if(best.count(b))two=min(two,best[b]);
  if(best.count(3)){double gap=double(best[3]-two)/n;if(gap<bestgap){bestgap=gap;printf("gap/n %.4f two=%ld three=%ld L=",gap,two,best[3]);for(int x:L)printf("%d ",x);puts("");fflush(stdout);}if(best[3]==two)ties++;if(best[3]<two){puts("COUNTEREXAMPLE");return 0;}}
 }printf("k=%d D's %ld ties %d\n",k,nD,ties);}
