// For each finite A (min 0, max D): graph of boundary states, trimmed to bi-infinite walks.
// Reports sets A with a branching state (so non-periodic tilings) but no strongly connected
// component containing two different cycles (zero entropy).
#include <bits/stdc++.h>
using namespace std; typedef unsigned u;
int main(int c,char**v){int D0=atoi(v[1]),D1=atoi(v[2]);
for(int D=D0;D<=D1;D++){long tile=0,branch=0,bad=0;int N=1<<D; // state: occupied offsets 1..D-> bits 0..D-1 (offset 0 is free)
 vector<int> to(2*N),in(N),st;vector<char> dead(N);
 for(u m=0;m<(1u<<(D-1));m++){u A=1|(m<<1)|(1u<<D),R=0;for(int i=0;i<=D;i++)if(A>>i&1)R|=1u<<(D-i);
  if(R<A)continue; int k=(A==R)?1:2;
  fill(in.begin(),in.end(),0);fill(dead.begin(),dead.end(),0);st.clear();
  for(int s=0;s<N;s++)for(int j=0;j<2;j++){to[2*s+j]=-1;if(j>=k)continue;u o=(u)s<<1,P=j?R:A;if(o&P)continue;u n=o|P;n>>=__builtin_ctz(~n);
    to[2*s+j]=n>>1;in[n>>1]++;}
  // the two moves lead to different states? keep them as separate edges (multigraph)
  // peel in-degree 0
  for(int s=0;s<N;s++)if(!in[s]){dead[s]=1;st.push_back(s);}
  while(st.size()){int s=st.back();st.pop_back();for(int j=0;j<2;j++){int t=to[2*s+j];if(t>=0&&!--in[t]&&!dead[t]){dead[t]=1;st.push_back(t);}}}
  vector<int> al;for(int s=0;s<N;s++)if(!dead[s])al.push_back(s);
  // peel out-degree 0
  bool ch=true;while(ch){ch=false;for(int s:al)if(!dead[s]){bool ok=false;for(int j=0;j<2;j++){int t=to[2*s+j];if(t>=0&&dead[t])to[2*s+j]=-1;else if(t>=0)ok=true;}if(!ok){dead[s]=1;ch=true;}}}
  vector<int> a2;for(int s:al)if(!dead[s])a2.push_back(s);
  if(a2.empty())continue;tile++;bool br=false;for(int s:a2)if(to[2*s]>=0&&to[2*s+1]>=0)br=true;if(!br)continue;branch++;
  // for a branching state s: some branching state reaches itself by both edges <=> SCC with two cycles
  bool ent=false;for(int s:a2){if(ent)break;if(to[2*s]<0||to[2*s+1]<0)continue;int cnt=0;for(int j=0;j<2;j++){set<int> seen;vector<int> q{to[2*s+j]};seen.insert(q[0]);bool f=q[0]==s;while(q.size()&&!f){int x=q.back();q.pop_back();for(int i=0;i<2;i++){int t=to[2*x+i];if(t<0)continue;if(t==s){f=true;break;}if(seen.insert(t).second)q.push_back(t);}}cnt+=f;}if(cnt==2)ent=true;}
  if(!ent){bad++;if(bad<=6){printf("ZERO-ENTROPY NONPERIODIC D=%d A={",D);for(int i=0;i<=D;i++)if(A>>i&1)printf("%d,",i);printf("}\n");}}
 }
 printf("D=%d tiles=%ld nonperiodic=%ld zero-entropy-nonperiodic=%ld\n",D,tile,branch,bad);fflush(stdout);}
}
