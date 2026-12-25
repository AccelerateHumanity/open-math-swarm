// stdin graph6 -> print exactly minor-minimal 4-connected nonhamiltonian ones
#include "g.h"
int main(){string s;long t=0,c=0,mn=0;while(getline(cin,s)){if(s.empty()||s[0]=='>')continue;t++;G g=parse(s);if(!conn4(g)||ham(g))continue;c++;G o;if(properMinor(g,o))continue;mn++;printf("%s n=%d m=%d conform=%d alpha=%d deg",s.c_str(),g.n,g.m(),conform(g),indep(g));for(int i=0;i<g.n;i++)printf(" %d",__builtin_popcount(g.a[i]));puts("");fflush(stdout);}fprintf(stderr,"read %ld 4conn-nonham %ld minimal %ld\n",t,c,mn);}
