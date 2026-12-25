// N=6 flag products for pointed 3-graphs. input: file of canonical codes (u64). output: records (H,block,a,b,w)
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long U; typedef long long ll;
int T6[20][3],I6[6][6][6],I5[5][5][5],I4[4][4][4];
int main(int c_,char**v_){int c=0;for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)for(int k=j+1;k<6;k++){T6[c][0]=i;T6[c][1]=j;T6[c][2]=k;I6[i][j][k]=c++;}
 FILE*f=fopen(v_[1],"rb");vector<U>H;U x;while(fread(&x,8,1,f)==1)H.push_back(x);
 auto sub=[&](U h,const int*vs,int n){U r=0;int c=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++){int s[3]={vs[i],vs[j],vs[k]};sort(s,s+3);int e=(h>>(3*I6[s[0]][s[1]][s[2]]))&7,d=e&3,o3=e>>2;if((vs[i]>vs[j])^(vs[i]>vs[k])^(vs[j]>vs[k]))o3^=1;if(d){int o=s[d-1];d=o==vs[i]?1:o==vs[j]?2:3;}r|=(U)(d|(o3<<2))<<(3*c++);}return r;};
 vector<char> act(H.size(),0); bool ev=false; vector<double> Q; vector<ll> qo; vector<int> qs; FILE*vf=0; unordered_map<U,double> s5;
 if(c_>4&&string(v_[4])!="-"){FILE*a=fopen(v_[4],"rb");ll i;while(fread(&i,8,1,a)==1)act[i]=1;}
 if(c_>5&&string(v_[5])!="-"){ev=true;ifstream m(v_[3]);ll k;int z;ll o=0;while(m>>k>>z){qo.push_back(o);qs.push_back(z);o+=(ll)z*z;}Q.resize(o);FILE*q=fopen(v_[5],"rb");if(fread(Q.data(),8,o,q)!=(size_t)o)return 1;vf=fopen(v_[6],"wb");}
 if(c_>7){ifstream m(v_[7]);U k;double z;while(m>>k>>z)s5[k]=z;FILE*l=fopen(v_[6],"wb");for(U h:H){double t=0;for(int v=0;v<6;v++){int S[5],k=0;for(int x=0;x<6;x++)if(x!=v)S[k++]=x;t+=s5.at(sub(h,S,5));}t/=6;fwrite(&t,8,1,l);}fclose(l);}
 map<ll,int> types; vector<unordered_map<U,int>> fl; FILE*g=fopen(v_[2],"wb"); ll nrec=0;
 auto block=[&](ll key){auto it=types.find(key);if(it!=types.end())return it->second;int id=types.size();types[key]=id;fl.emplace_back();return id;};
 auto fid=[&](int b,U code){auto it=fl[b].find(code);if(it!=fl[b].end())return it->second;int id=fl[b].size();fl[b][code]=id;return id;};
 for(size_t hi=0;hi<H.size();hi++){U h=H[hi]; map<array<int,3>,double> cnt;
  auto add=[&](int b,int a1,int a2,double w){ if(a1==a2)cnt[{b,a1,a1}]+=w; else if(a1<a2)cnt[{b,a1,a2}]+=w/2; else cnt[{b,a2,a1}]+=w/2;}; // symmetric entry value
  int b0=block(-1); for(int a=1;a<6;a++)for(int b=a+1;b<6;b++){int A[3]={0,a,b},B[3],k=0;for(int q=0;q<6;q++)if(q!=0&&q!=a&&q!=b)B[k++]=q;add(b0,fid(b0,(sub(h,A,3)&3)?1:0),fid(b0,(sub(h,B,3)&3)?1:0),1);}
  int b2=block(-2); for(int i=0;i<6;i++)for(int j=0;j<6;j++)if(i!=j){int r[4],k=0;for(int q=0;q<6;q++)if(q!=i&&q!=j)r[k++]=q;
    for(int m=1;m<4;m++){int A[4]={i,j,r[0],r[m]},B[4]={i,j,-1,-1};int z=2;for(int q=1;q<4;q++)if(q!=m)B[z++]=r[q];
     auto cf=[&](int*V){int W[4]={V[0],V[1],V[3],V[2]};return min(sub(h,V,4),sub(h,W,4));}; add(b2,fid(b2,cf(A)),fid(b2,cf(B)),.5);}}
  for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){int r[4],k=0;for(int q=0;q<6;q++)if(q!=i&&q!=j)r[k++]=q;
    U best=~0ull;int p[4]={0,1,2,3};vector<array<int,4>>R;do{int V[4]={r[p[0]],r[p[1]],r[p[2]],r[p[3]]};U s=sub(h,V,4);if(s<best)best=s,R.clear();if(s==best)R.push_back({V[0],V[1],V[2],V[3]});}while(next_permutation(p,p+4));
    int b=block(best);for(auto&V:R){int A[5]={V[0],V[1],V[2],V[3],i},B[5]={V[0],V[1],V[2],V[3],j};add(b,fid(b,sub(h,A,5)),fid(b,sub(h,B,5)),1.0/R.size());}}
  double val=0;for(auto&t:T6)val+=((h>>(3*I6[t[0]][t[1]][t[2]]))&3)!=0;val/=20;if(ev){for(auto&e:cnt){int b=e.first[0],i=e.first[1],j=e.first[2];val-=(i==j?1:2)*e.second*Q[qo[b]+(ll)i*qs[b]+j];}fwrite(&val,8,1,vf);}
  if(act[hi])for(auto&e:cnt){int q[4]={(int)hi,e.first[0],e.first[1],e.first[2]};fwrite(q,4,4,g);fwrite(&e.second,8,1,g);nrec++;}
 }
 fclose(g); if(vf)fclose(vf); if(ev)return 0; FILE*m=fopen(v_[3],"w");vector<ll>key(types.size());for(auto&t:types)key[t.second]=t.first;for(size_t b=0;b<key.size();b++){fprintf(m,"%lld %zu\n",key[b],fl[b].size());printf("type %lld flags %zu\n",key[b],fl[b].size());}
 FILE*F=fopen((string(v_[3])+".flags").c_str(),"w");for(size_t b=0;b<fl.size();b++)for(auto&e:fl[b])fprintf(F,"%zu %d %llu\n",b,e.second,e.first);
 printf("H %zu rec %lld\n",H.size(),nrec);}
