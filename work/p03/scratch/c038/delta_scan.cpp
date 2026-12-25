// reads file from delta_gen2; finds pairs j<=k with fl[k]<=2fl[j](1+1e-9) and (lo[k]-lo[j]) in set(lo); prints indices
#include <cstdio>
#include <cstdint>
#include <vector>
#include <unordered_set>
#include <algorithm>
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"rb"); uint64_t n; fread(&n,8,1,f);
  std::vector<uint64_t> lo(n); std::vector<double> fl(n);
  fread(lo.data(),8,n,f); fread(fl.data(),8,n,f); fclose(f);
  std::vector<uint64_t> srt(lo); std::sort(srt.begin(),srt.end());
  long cnt=0; long ops=0; const uint64_t B=1ull<<31; std::vector<uint64_t> bits(B/64,0);
  for(auto x:lo){uint64_t h=(x*0x9E3779B97F4A7C15ull)>>33; bits[h>>6]|=1ull<<(h&63);}
  for(uint64_t j=0;j<n;j++){
    double lim=2*fl[j]*(1+1e-9);
    for(uint64_t k=j;k<n && fl[k]<=lim;k++){
      uint64_t d=lo[k]-lo[j]; ops++;
      uint64_t hh=(d*0x9E3779B97F4A7C15ull)>>33; if(((bits[hh>>6]>>(hh&63))&1) && std::binary_search(srt.begin(),srt.end(),d)){ printf("%lu %lu\n",j,k); cnt++; }
    }
  }
  fprintf(stderr,"n=%lu ops=%ld hits=%ld\n",n,ops,cnt);
}
