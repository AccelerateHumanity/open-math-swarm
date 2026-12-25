// Dijkstra-like search: rewrite word (trace normal form) to empty using relators of E(6)
#include <bits/stdc++.h>
using namespace std; typedef string W;
int id[6][6]; int A[15],B[15]; bool com[15][15];
W nf(const W&w){ // reduce + lexicographic normal form in right-angled Coxeter group
  W r; for(char c:w){ int i=r.size()-1; bool done=false; for(;i>=0;i--){ if(r[i]==c){r.erase(i,1);done=true;break;} if(!com[(int)r[i]][(int)c])break;} if(!done) r.push_back(c);}
  W o; W q=r; while(q.size()){int best=-1; for(int i=0;i<(int)q.size();i++){bool ok=true; for(int j=0;j<i&&ok;j++) if(!com[(int)q[j]][(int)q[i]]||q[j]==q[i]) ok=false; if(ok&&(best<0||q[i]<q[best]))best=i;} o.push_back(q[best]); q.erase(best,1);} return o;}
int main(int c,char**v){int cap=atoi(v[1]); size_t lim=atol(v[2]); int k=0; for(int a=0;a<6;a++)for(int b=a+1;b<6;b++){A[k]=a;B[k]=b;id[a][b]=id[b][a]=k++;}
 for(int i=0;i<15;i++)for(int j=0;j<15;j++)com[i][j]=i!=j&&A[i]!=A[j]&&A[i]!=B[j]&&B[i]!=A[j]&&B[i]!=B[j];
 set<W> R; for(int a=0;a<6;a++)for(int b=a+1;b<6;b++)for(int d=b+1;d<6;d++)for(int e=d+1;e<6;e++){int P[3][2]={{id[a][b],id[d][e]},{id[a][d],id[b][e]},{id[a][e],id[b][d]}};int p[3]={0,1,2};do for(int m=0;m<8;m++){W w;for(int i=0;i<3;i++){int s=m>>i&1;w.push_back(P[p[i]][s]);w.push_back(P[p[i]][1-s]);}for(int r=0;r<6;r++)R.insert(w.substr(r)+w.substr(0,r));}while(next_permutation(p,p+3));}
 vector<W> rel(R.begin(),R.end()); fprintf(stderr,"%zu relators\n",rel.size());
 // index by first two letters
 vector<vector<W>> by(225); for(auto&w:rel)by[w[0]*15+w[1]].push_back(w);
 unordered_map<W,W> par; vector<deque<W>> Q(cap+1);
 W s; for(int x:{id[0][1],id[0][2],id[0][1],id[1][2]})s.push_back(x); s=nf(s); par[s]=s; Q[s.size()].push_back(s);
 auto pr=[&](const W&w){for(char x:w)printf("%d%d ",A[(int)x]+1,B[(int)x]+1);puts("");};
 while(par.size()<lim){int l=0;while(l<=cap&&Q[l].empty())l++; if(l>cap){puts("exhausted");break;} W w=Q[l].front();Q[l].pop_front();
  if(w.empty()){vector<W>p;W x=w;while(par[x]!=x){p.push_back(x);x=par[x];}p.push_back(x);reverse(p.begin(),p.end());for(auto&y:p)pr(y);printf("steps %zu states %zu\n",p.size()-1,par.size());return 0;}
  int n=w.size(); for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){ bool ok=true; // letters i,j can be made adjacent?
    for(int t=i+1;t<j&&ok;t++) if(!com[(int)w[t]][(int)w[j]]) ok=false; if(!ok)continue;
    // w = pre a mid b suf = pre a b mid suf ; insert inverse relator beginning with a b
    W pre=w.substr(0,i),mid=w.substr(i+1,j-i-1),suf=w.substr(j+1);
    for(auto&r:by[w[i]*15+w[j]]){W q(r.rbegin(),r.rbegin()+4); W z=nf(pre+q+mid+suf); if((int)z.size()<=cap&&!par.count(z)){par[z]=w;Q[z.size()].push_back(z);}}}
 }
 printf("no; states %zu\n",par.size());}
