// good sets: for colour adjacency masks, good[S]=1 iff induced colour-c graph on S has diameter<=3 (S nonempty)
#include <cstdint>
#include <vector>
#include <cstring>
extern "C" {
void goodsets(int n,const uint32_t*adj,uint8_t*good){
  uint32_t N=1u<<n; good[0]=0;
  for(uint32_t S=1;S<N;S++){
    bool ok=true; uint32_t B1[20];
    for(uint32_t t=S;t;t&=t-1){int v=__builtin_ctz(t);B1[v]=(adj[v]&S)|(1u<<v);}
    for(uint32_t t=S;t&&ok;t&=t-1){int v=__builtin_ctz(t);
      uint32_t b2=0;for(uint32_t q=B1[v];q;q&=q-1)b2|=B1[__builtin_ctz(q)];
      uint32_t b3=0;for(uint32_t q=b2;q;q&=q-1)b3|=B1[__builtin_ctz(q)];
      if(b3!=S)ok=false;}
    good[S]=ok;
  }
}
// list covers (S,c,T,d) with S|T=V; returns up to max, minimising nothing; caller picks
int covers(int n,const uint8_t*g0,const uint8_t*g1,uint32_t*out,int max){
  uint32_t V=(1u<<n)-1;int k=0;const uint8_t*g[2]={g0,g1};
  std::vector<uint32_t> L[2];
  for(int c=0;c<2;c++)for(uint32_t S=1;S<=V;S++)if(g[c][S])L[c].push_back(S);
  for(int c=0;c<2;c++)for(uint32_t S:L[c]){uint32_t R=V&~S;
    for(int d=c;d<2;d++){
      // T = R | sub of S
      for(uint32_t s=S;;s=(s-1)&S){uint32_t T=R|s; if(T&&g[d][T]&&!(c==d&&T<S)){out[4*k]=S;out[4*k+1]=c;out[4*k+2]=T;out[4*k+3]=d;if(++k>=max)return k;}
        if(!s)break;}
    }}
  return k;}
}
