// 30 involutions = vertices of the Tutte 8-cage (15 duads, 15 synthemes); distance<=2 commute; vertex = product of its 3 neighbours
#include <bits/stdc++.h>
using namespace std; typedef string W;
int N[30][3]; bool com[30][30]; string nm[30];
W nf(const W&w){ W r; for(char c:w){ int i=r.size()-1; bool done=false; for(;i>=0;i--){ if(r[i]==c){r.erase(i,1);done=true;break;} if(!com[(int)r[i]][(int)c])break;} if(!done) r.push_back(c);}
  W o; W q=r; while(q.size()){int best=-1; for(int i=0;i<(int)q.size();i++){bool ok=true; for(int j=0;j<i&&ok;j++) if(!com[(int)q[j]][(int)q[i]]) ok=false; if(ok&&(best<0||q[i]<q[best]))best=i;} o.push_back(q[best]); q.erase(best,1);} return o;}
int main(int c,char**v){int cap=atoi(v[1]); size_t lim=atol(v[2]); int tgt=atoi(v[3]); int id[7][7],k=0; vector<array<int,2>>P;
 for(int a=1;a<7;a++)for(int b=a+1;b<7;b++){id[a][b]=id[b][a]=k;P.push_back({a,b});nm[k]=to_string(a)+to_string(b);k++;}
 vector<int> dg(30,0); auto disj=[&](int i,int j){return P[i][0]!=P[j][0]&&P[i][0]!=P[j][1]&&P[i][1]!=P[j][0]&&P[i][1]!=P[j][1];};
 for(int i=0;i<15;i++)for(int j=i+1;j<15;j++)for(int l=j+1;l<15;l++)if(disj(i,j)&&disj(i,l)&&disj(j,l)){int t=0;for(int x:{i,j,l}){N[k][t++]=x;N[x][dg[x]++]=k;}nm[k]="["+nm[i]+"|"+nm[j]+"|"+nm[l]+"]";k++;}
 for(int i=0;i<30;i++){for(int a:N[i]){com[i][a]=com[a][i]=true;for(int b:N[i])if(a!=b)com[a][b]=true;}}
 auto syn=[&](int a,int b,int d){for(int i=15;i<30;i++){set<int>s(N[i],N[i]+3);if(s.count(a)&&s.count(b)&&s.count(d))return i;}return -1;};
 W s; if(tgt==0) for(int x:{id[1][2],syn(id[1][3],id[2][4],id[5][6]),id[1][2],syn(id[1][4],id[2][3],id[5][6])})s.push_back(x);
 else for(int x:{id[1][2],id[1][3],id[1][2],id[2][3]})s.push_back(x);
 // relators as 4-words
 vector<vector<W>> by(900),one(30); for(int i=0;i<30;i++){int q[4]={i,N[i][0],N[i][1],N[i][2]};sort(q,q+4);do{by[q[0]*30+q[1]].push_back(W{(char)q[2],(char)q[3]});if(q[1]<q[2]&&q[2]<q[3])one[q[0]].push_back(W{(char)q[1],(char)q[2],(char)q[3]});}while(next_permutation(q,q+4));}
 unordered_map<W,W> par; vector<deque<W>> Q(cap+1); s=nf(s); par[s]=s; Q[s.size()].push_back(s);
 auto pr=[&](const W&w){for(char x:w)printf("%s ",nm[(int)x].c_str());puts("");};
 while(par.size()<lim){int l=0;while(l<=cap&&Q[l].empty())l++; if(l>cap){puts("exhausted");break;} W w=Q[l].front();Q[l].pop_front();
  if(w.empty()){vector<W>p;W x=w;while(par[x]!=x){p.push_back(x);x=par[x];}p.push_back(x);reverse(p.begin(),p.end());for(auto&y:p)pr(y);printf("steps %zu states %zu\n",p.size()-1,par.size());return 0;}
  int n=w.size(); auto add=[&](const W&y){W z=nf(y); if((int)z.size()<=cap&&!par.count(z)){par[z]=w;Q[z.size()].push_back(z);}};
  for(int i=0;i<n;i++){ for(auto&r:one[(int)w[i]])add(w.substr(0,i)+r+w.substr(i+1));
   for(int j=i+1;j<n;j++){ bool ok=true; for(int t=i+1;t<j&&ok;t++) if(!com[(int)w[t]][(int)w[j]]) ok=false; if(!ok)continue;
    for(auto&r:by[w[i]*30+w[j]]) add(w.substr(0,i)+r+w.substr(i+1,j-i-1)+w.substr(j+1));}}
 }
 printf("no; states %zu\n",par.size());}
