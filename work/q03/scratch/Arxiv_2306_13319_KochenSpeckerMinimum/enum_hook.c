/* Stage 1 hook for nauty's genbg.  First class = vectors, second class = bases.
   Emits every accepted bipartite graph whose bases cover all vectors, for every number of bases.
   Record: 1 byte b, then 3b bytes. */
#include <stdio.h>
#include <stdlib.h>
#include "gtools.h"
int KS_MINB = 0;
static long total_nodes=0, finals=0, byb[64];
int ks_prune2(graph *g,int *deg,int n1,int n2,int maxn2)
{
    int i; unsigned char rec[200]; int k=0;
    static int init=0;
    if(!init){ char*e=getenv("KS_MINB"); if(e) KS_MINB=atoi(e); init=1; }
    ++total_nodes;
    if (n2==maxn2) { fprintf(stderr,"LEVEL OVERFLOW: raise n2\n"); exit(3); }
    for(i=0;i<n1;++i) if(deg[i]==0) return 0;
    ++finals; ++byb[n2];
    if (n2<KS_MINB) return 0;
    rec[k++]=n2;
    for(i=n1;i<n1+n2;++i){ setword w=g[i]; while(w){ int j=FIRSTBITNZ(w); w^=bit[j]; rec[k++]=j; } }
    if(k!=1+3*n2){fprintf(stderr,"bad record\n");exit(4);}
    fwrite(rec,1,k,stdout);
    return 0;
}
void ks_summary(nauty_counter nout,double cpu)
{   int i; fprintf(stderr,"nodes %ld finals %ld cpu %.1f byb",total_nodes,finals,cpu);
    for(i=0;i<64;++i) if(byb[i]) fprintf(stderr," %d:%ld",i,byb[i]);
    fprintf(stderr,"\n"); }
