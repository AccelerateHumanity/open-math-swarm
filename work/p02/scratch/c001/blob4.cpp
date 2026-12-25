// Weakly 2k-connected graphs of large min degree without k-strong orientation: compressed model.
// blobs = huge cliques; joints = vertices joined (plentifully) to a set of blobs; wires = single edges between ends (blob or joint)
#include <bits/stdc++.h>
using namespace std; typedef unsigned u; mt19937 r;
int k,m,q,Z=0,z=0,DM=0,VC=0; vector<u>J; vector<pair<int,int>>W; // end id: <m blob, >=m joint id-m
int cls[12];
void uf(u U){for(int i=0;i<m;i++)cls[i]=(i<z&&(U>>(q+i)&1))?20+0*i:i;for(int j=0;j<q;j++)if(!(U>>j&1)){int f=-1;for(int b=0;b<m;b++)if((J[j]>>b&1)&&cls[b]!=20){if(f<0)f=cls[b];else{int g=cls[b];for(int x=0;x<m;x++)if(cls[x]==g)cls[x]=f;}}}}
int C(int e){return e<m?cls[e]:cls[__builtin_ctz(J[e-m])];}
bool dead(int e,u U){return e>=m?(U>>(e-m)&1):(e<z&&(U>>(q+e)&1));}
bool weak(){for(size_t i=0;i<W.size();i++){auto e=W[i];if(e.first>=m||e.first<z)if(e.second>=m||e.second<z){if(e.first==e.second)return false;for(size_t j=0;j<i;j++){auto f=W[j];if((f.first==e.first&&f.second==e.second)||(f.first==e.second&&f.second==e.first))return false;}}}for(int i=0;i<z;i++){int d=0;for(auto&e:W)d+=(e.first==i)+(e.second==i);if(d<DM)return false;}for(u U=0;U<(1u<<(q+z));U++){int s=__builtin_popcount(U);if(s>=(VC?2*k:k))continue;uf(U);vector<int>id;for(int i=0;i<m;i++)if(cls[i]==i)id.push_back(i);
  // representative may not be itself; normalise
  set<int>st(cls,cls+m);st.erase(20);id.assign(st.begin(),st.end());int c=id.size();if(c<=1)continue;
  int pos[32];for(int i=0;i<c;i++)pos[id[i]]=i;
  vector<pair<int,int>>w;for(auto&e:W)if(!dead(e.first,U)&&!dead(e.second,U)){int a=pos[C(e.first)],b=pos[C(e.second)];if(a!=b)w.push_back({a,b});}
  for(u S=1;S<(1u<<(c-1));S++){int d=0;for(auto&e:w)d+=((S>>e.first)^(S>>e.second))&1;if(d<(VC?2*k-s:2*(k-s)))return false;}}
 return true;}
bool orient(){ // any orientation with all (k-1)-deletions strong
 vector<pair<u,u>>cons;for(u U=0;U<(1u<<(q+z));U++){if(__builtin_popcount(U)!=min(k-1,q+z))continue;uf(U);set<int>st(cls,cls+m);st.erase(20);vector<int>id(st.begin(),st.end());int c=id.size();if(c<=1)continue;int pos[32];for(int i=0;i<c;i++)pos[id[i]]=i;
  for(u S=1;S<(1u<<(c-1));S++){u P=0,Q=0;for(size_t i=0;i<W.size();i++){auto e=W[i];if(dead(e.first,U)||dead(e.second,U))continue;int a=S>>pos[C(e.first)]&1,b=S>>pos[C(e.second)]&1;if(a&&!b)P|=1u<<i;if(b&&!a)Q|=1u<<i;}cons.push_back({P,Q});}}
 sort(cons.begin(),cons.end(),[](auto a,auto b){return __builtin_popcount(a.first|a.second)<__builtin_popcount(b.first|b.second);});cons.erase(unique(cons.begin(),cons.end()),cons.end());
 int w=W.size(); // DPLL by wires
 function<bool(int,u,u)>go=[&](int i,u T,u F)->bool{ // T: oriented first->second, F reversed
   for(auto&c:cons){ // out possible: P&~F | Q&~T ; in possible: P&~T | Q&~F
     u o=(c.first&~F)|(c.second&~T), in=(c.first&~T)|(c.second&~F); if(!o||!in)return false;}
   if(i==w)return true; return go(i+1,T|1u<<i,F)||(i>0&&go(i+1,T,F|1u<<i));};
 return go(0,0,0);}
int main(int c,char**v){k=atoi(v[1]);double T=atof(v[2]);r.seed(atoi(v[3]));if(c>4)Z=atoi(v[4]);if(c>5)DM=atoi(v[5]);if(c>6)VC=atoi(v[6]);auto t0=clock();long cnt=0;map<int,int>hw;int found=0;
 while(clock()-t0<T*CLOCKS_PER_SEC&&found<100000){m=2+Z+r()%3;q=k-1+r()%5;z=min(m-2,Z);if(z<0)z=0;q=max(q-z,0);J.assign(q,0);for(auto&x:J)do x=(r()%(1u<<m))>>z<<z;while(!x);
  if(r()%2)for(auto&x:J)if(r()%2)x=1u<<(z+r()%(m-z));
  int w=10+DM/2+r()%16;if(w>30)w=30;W.clear();for(int i=0;i<w;i++){int a,b;do{a=r()%(m+q);b=r()%(m+q);if(r()%3==0)a=r()%m;if(z&&r()%2)a=r()%z;}while(a==b);W.push_back({a,b});}
  if(!weak())continue;
  // random minimisation: remove wires, detach joints, move wire ends blob->joint
  bool ch=true;while(ch){ch=false;vector<int>op;for(int i=0;i<(int)W.size();i++)op.push_back(i);for(int j=0;j<q*m;j++)op.push_back(1000+j);for(int j=0;j<(int)W.size()*2*q;j++)if(r()%3==0)op.push_back(5000+j);shuffle(op.begin(),op.end(),r);
   auto sW=W;auto sJ=J;
   for(int o:op){sW=W;sJ=J;if(o<1000){if(o>=(int)W.size())continue;W.erase(W.begin()+o);}else if(o<5000){int j=(o-1000)/m,b=(o-1000)%m;if(!(J[j]>>b&1)||__builtin_popcount(J[j])<2)continue;J[j]&=~(1u<<b);}
    else{int x=o-5000;int i=x/(2*q),y=x%(2*q);if(i>=(int)W.size())continue;int&e=(y&1)?W[i].second:W[i].first;int f=(y&1)?W[i].first:W[i].second;int j=y/2;if(e>=m||f==m+j||!(J[j]>>e&1))continue;e=m+j;}
    if(weak())ch=true;else{W=sW;J=sJ;}}}
  cnt++;hw[W.size()]++;
  if(!orient()){found++;if(found<4)printf("COUNTER k=%d blobs=%d(small %d) joints=%d J:",k,m,z,q);if(found<4)for(u x:J){if(found<4)printf(" {");for(int b=0;b<m;b++)if(x>>b&1)printf("%d",b);printf("}");}if(found<4)printf(" W:");if(found<4)for(auto&e:W)printf(" %s%d-%s%d",e.first<m?"b":"j",e.first<m?e.first:e.first-m,e.second<m?"b":"j",e.second<m?e.second:e.second-m);if(found<4)puts("");fflush(stdout);}
 }
 printf("found %d ",found);printf("Z=%d DM=%d VC=%d ",Z,DM,VC);printf("tested %ld minimal instances;",cnt);for(auto&x:hw)printf(" %d:%d",x.first,x.second);puts("");}
