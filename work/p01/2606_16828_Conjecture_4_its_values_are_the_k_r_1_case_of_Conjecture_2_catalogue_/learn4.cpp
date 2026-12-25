#include "crimw.h"
// learn DFA from rows w.r.t. suffixes<=b, observe possible values on all words <=N, then grow Poss to a fixpoint and test (01)^n
int main(int c,char**v){int N=atoi(v[1]), b=atoi(v[2]), cap=atoi(v[3]); int b2=atoi(v[5]); int KK=atoi(v[6]); int M=c>4?atoi(v[4]):N; build(N);
 auto cls=[&](u w){int g=T[trim(w)]; return g>cap?cap:g;};
 map<vector<char>,int> id; vector<u> rep; vector<array<int,2>> d;
 // exact DFA for even values and odd 2s
 auto lab=[&](u w)->int{ w=trim(w); int g=T[w]; int o=len(w)%2; int k,L,R; if(!o) return min(g,3); score(w,k,L,R); return k<=KK?min(g,3)+10:(g==2?4:5);};
 vector<array<int,2>> e; { map<vector<char>,int> id; vector<u> rep; auto row=[&](u p){vector<char> r; for(int l=0;l<=b;l++) for(u s=0;s<(1ULL<<l);s++) r.push_back(lab((p<<l)|s)); return r;};
  id[row(1)]=0; rep.push_back(1); for(size_t i=0;i<rep.size();i++){array<int,2> t; for(int x=0;x<2;x++){u p=rep[i]<<1|x; assert(len(p)+b<=N); auto r=row(p); auto it=id.find(r); if(it==id.end()){it=id.emplace(r,(int)rep.size()).first;rep.push_back(p);} t[x]=it->second;} e.push_back(t);} printf("exact part %zu\n",e.size()); }
 auto row=[&](u p){ vector<char> r; int q=0; for(int i=len(p)-1;i>=0;i--) q=e[q][p>>i&1]; r.push_back(q&127); r.push_back(q>>7); for(int l=0;l<=b2;l++) for(u s=0;s<(1ULL<<l);s++) r.push_back(cls((p<<l)|s)); return r;};
 id[row(1)]=0; rep.push_back(1); bool ov=false;
 for(size_t i=0;i<rep.size();i++){ array<int,2> t; for(int x=0;x<2;x++){ u p=rep[i]<<1|x; if(len(p)+b2>N){ov=true;t[x]=i;continue;} auto r=row(p); auto it=id.find(r); if(it==id.end()){it=id.emplace(r,(int)rep.size()).first; rep.push_back(p);} t[x]=it->second;} d.push_back(t);}
 int Q=rep.size(); printf("b=%d states %d overflow %d maxrep %d\n",b,Q,ov,len(rep.back())); if(ov) return 0;
 vector<int> P(Q,0); { vector<int> st(2ULL<<M); st[1]=0; for(u w=1;w<(2ULL<<M);w++){ if(w>1) st[w]=d[st[w>>1]][w&1]; P[st[w]]|=1<<cls(w);} }
 { map<int,int>h; for(int x:P) h[x]++; printf("initial Poss:"); for(auto&p:h) printf(" %x:%d",p.first,p.second); puts("");}
 // reachable (q,S)
 map<pair<int,vector<int>>,int> R; vector<pair<int,vector<int>>> Lq; vector<char> chk; vector<pair<int,int>> dummy;
 auto add=[&](int q,vector<int> S,bool one){ sort(S.begin(),S.end()); S.erase(unique(S.begin(),S.end()),S.end()); auto it=R.find({q,S}); if(it==R.end()){R[{q,S}]=Lq.size(); Lq.push_back({q,S}); chk.push_back(one);} else if(one) chk[it->second]=1; };
 add(d[0][0],{0},false); size_t mx=0;
 for(size_t i=0;i<Lq.size();i++){ auto cur=Lq[i]; mx=max(mx,cur.second.size()); for(int x=0;x<2;x++){ vector<int> S{cur.first}; for(int s:cur.second) S.push_back(d[s][x]); add(d[cur.first][x],S,x==1);} if(Lq.size()>3000000){puts("too many");return 0;} }
 printf("pairs %zu maxS %zu loop1 %d\n",Lq.size(),mx,d[0][1]==0);
 bool ch=true; int it=0; int cntp=0; while(ch){ ch=false; it++; for(int q=0;q<Q;q++){ int t=d[q][0]; if((P[t]|P[q])!=P[t]){P[t]|=P[q];ch=true;} }
  for(size_t i=0;i<Lq.size();i++) if(chk[i]){ int all=0,cert=0; for(int s:Lq[i].second){all|=P[s]; if(__builtin_popcount(P[s])==1) cert|=P[s];} int D=0; for(int g=0;g<=cap;g++){ if(g<cap&&(cert>>g&1)) continue; if((all&((1<<g)-1))==(1<<g)-1) D|=1<<g;} int q=Lq[i].first; if(D&~P[q]){ if(it<=2&&cntp++<8) printf("  it%d q rep %s P%x += %x ; opts:",it,str(rep[q]).c_str(),P[q],D),[&]{for(int s:Lq[i].second) printf(" %s:%x",str(rep[s]).c_str(),P[s]); puts("");}(); P[q]|=D;ch=true;} } }
 { map<int,int>h; for(int x:P) h[x]++; printf("final Poss (%d it):",it); for(auto&p:h) printf(" %x:%d",p.first,p.second); puts("");}
 int q=0; printf("staircase:"); for(int n=1;n<=40;n++){ q=d[d[q][0]][1]; printf(" %x",P[q]); } puts(""); }
