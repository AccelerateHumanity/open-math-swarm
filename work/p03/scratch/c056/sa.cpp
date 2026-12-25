#include <bits/stdc++.h>
using namespace std;
int n; bool A[40][40]; int deg[40];
vector<pair<int,int>> E; vector<int> inc[40]; bool matched[40]; int best;
void rec(int sz){ if(sz>=best) return; int e=-1; for(int i=0;i<(int)E.size();i++) if(!matched[E[i].first]&&!matched[E[i].second]){e=i;break;}
 if(e<0){best=sz;return;} int u=E[e].first,v=E[e].second;
 for(int w:{u,v}) for(int f:inc[w]){int a=E[f].first,b=E[f].second; if(matched[a]||matched[b])continue; if(w==v&&(a==u||b==u))continue; matched[a]=matched[b]=1; rec(sz+1); matched[a]=matched[b]=0;} }
bool connected(){ vector<int> s(n,0); vector<int> st={0}; s[0]=1; int c=1; while(!st.empty()){int x=st.back();st.pop_back(); for(int y=0;y<n;y++) if(A[x][y]&&!s[y]){s[y]=1;c++;st.push_back(y);}} return c==n;}
double score(){ if(!connected()) return -1e9; E.clear(); for(int i=0;i<n;i++)inc[i].clear();
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++) if(A[i][j]){inc[i].push_back(E.size());inc[j].push_back(E.size());E.push_back({i,j});}
 double H=0; for(auto&p:E) H+=2.0/(deg[p.first]+deg[p.second]);
 memset(matched,0,sizeof matched); best=n; rec(0); return best-H; }
int main(int argc,char**argv){ n=atoi(argv[1]); mt19937 R(atoi(argv[2]));
 double gbest=-1e9;
 for(int rs=0;rs<200;rs++){
 memset(A,0,sizeof A); memset(deg,0,sizeof deg);
 // random tree
 for(int i=1;i<n;i++){ int p; do p=R()%i; while(deg[p]>=4); A[i][p]=A[p][i]=1;deg[i]++;deg[p]++;}
 double cur=score(); double T=0.3;
 for(int it=0;it<20000;it++){ int i=R()%n,j=R()%n; if(i==j)continue;
   if(A[i][j]){A[i][j]=A[j][i]=0;deg[i]--;deg[j]--;} else { if(deg[i]>=4||deg[j]>=4) continue; A[i][j]=A[j][i]=1;deg[i]++;deg[j]++;}
   double s=score();
   if(s>=cur || exp((s-cur)/T)> (R()%100000)/100000.0){cur=s;} else { if(A[i][j]){A[i][j]=A[j][i]=0;deg[i]--;deg[j]--;} else {A[i][j]=A[j][i]=1;deg[i]++;deg[j]++;} }
   T*=0.9997;
   if(cur>gbest+1e-9){gbest=cur; printf("n=%d best %.4f :",n,gbest); for(int a=0;a<n;a++)for(int b=a+1;b<n;b++) if(A[a][b]) printf(" %d-%d",a,b); printf("\n"); fflush(stdout);}
 }}
}
