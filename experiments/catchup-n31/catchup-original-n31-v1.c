/* Frozen runner: catchup-original-n31-v1, prepared for one authorized N=31 run.
   All-gap packed DP for profiling the original Catch-Up interval search.
   Two 16-bit outcome masks per remaining-set mask; no logical proof claimed. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include <sys/resource.h>

static uint16_t reverse16[65536];
static int shifts[2][32], reverse_shifts[2][32];
static unsigned nonzero_child[2][32];
static uint32_t *table, *proof_seen;
static uint64_t proof_ge,proof_le,proof_edges;
static double now(void) {
    struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);
    return t.tv_sec+t.tv_nsec/1e9;
}
static int scalar(uint32_t mask,int gap) {
    if(!mask)return gap ? -1:0;
    int sum=0,best=-1;
    for(uint32_t r=mask;r;r&=r-1)sum+=__builtin_ctz(r)+1;
    if(sum<=gap)return sum==gap?0:-1;
    for(uint32_t r=mask;r;r&=r-1) {
        int x=__builtin_ctz(r)+1;
        int child=scalar(mask^(UINT32_C(1)<<(x-1)),abs(gap-x));
        int value=x>=gap?-child:child;
        if(value>best)best=value;
        if(best==1)break;
    }
    return best;
}
static int lookup(uint32_t mask,int gap) {
    int i=gap/2;
    return ((table[mask]>>i)&1)?1:((table[mask]>>(16+i))&1)?-1:0;
}
static void proof(uint32_t mask,int gap,int sum,int want_ge) {
    unsigned flag=UINT32_C(1)<<(gap/2+(want_ge?0:16));
    if(proof_seen[mask]&flag)return;
    proof_seen[mask]|=flag;
    if(want_ge)++proof_ge;else ++proof_le;
    int v=lookup(mask,gap);
    if((want_ge&&v<0)||(!want_ge&&v>0))abort();
    if(sum<=gap)return;
    int maximum=32-__builtin_clz(mask);
    if(want_ge&&2*maximum>sum+gap)return;
    for(uint32_t r=mask;r;r&=r-1) {
        unsigned bit=r&-r;
        int x=__builtin_ctz(bit)+1;
        int child=lookup(mask^bit,abs(gap-x));
        int value=(x>=gap)?-child:child;
        if(want_ge&&value<0)continue;
        ++proof_edges;
        proof(mask^bit,abs(gap-x),sum-x,(x>=gap)?!want_ge:want_ge);
        if(want_ge)break;
    }
}
int main(int argc,char**argv) {
    if(argc<2)return 2;
    int n=atoi(argv[1]),audit=(argc>2)?atoi(argv[2]):0,cert=(argc>3)?atoi(argv[3]):0;
    if(n<1||n>31||(audit && n>10)||cert)return 2;
    struct rlimit lim={UINT64_C(10)*1024*1024*1024,UINT64_C(10)*1024*1024*1024};
    if(setrlimit(RLIMIT_AS,&lim))return 5;
    for(unsigned a=0;a<65536;a++) {
        unsigned v=a,r=0;
        for(int i=0;i<16;i++){r=(r<<1)|(v&1);v>>=1;}
        reverse16[a]=r;
    }
    for(int p=0;p<2;p++)for(int x=1;x<=31;x++) {
        int q=p^(x&1),j=(x-p)/2;
        shifts[p][x]=j+q;
        reverse_shifts[p][x]=15-j;
        nonzero_child[p][x]=q?65535u:65534u;
    }
    uint64_t count=UINT64_C(1)<<n,edges=0,zero_rows=0;
    table=malloc(count*sizeof(*table));
    if(!table)return 3;
    table[0]=UINT32_C(0xfffe0000);
    uint64_t checksum=(UINT64_C(14695981039346656037)^table[0])*UINT64_C(1099511628211);
    double start=now();
    printf("{\"stage\":\"start\",\"n\":%d,\"table_bytes\":%llu,\"max_virtual_bytes\":%llu}\n",
           n,(unsigned long long)(count*sizeof(*table)),(unsigned long long)lim.rlim_cur);
    fflush(stdout);
    for(uint32_t mask=1;mask<count;mask++) {
        int p=__builtin_parity(mask&UINT32_C(0x55555555));
        unsigned w=0,l=65535;
        for(uint32_t r=mask;r;r&=r-1) {
            unsigned bit=r&-r;
            int x=__builtin_ctz(bit)+1;
            uint32_t child=table[mask^bit];
            unsigned cw=child&65535,cl=child>>16;
            unsigned same_mask=nonzero_child[p][x];
            int delta=shifts[p][x],revshift=reverse_shifts[p][x];
            unsigned wm=(((cw&same_mask)<<delta)&65535)|(reverse16[cl]>>revshift);
            unsigned lm=(((cl&same_mask)<<delta)&65535)|(reverse16[cw]>>revshift);
            w|=wm;l&=lm;++edges;
        }
        table[mask]=w|(l<<16);
        if(!table[mask])++zero_rows;
        if(w&l)abort();
        checksum=(checksum^table[mask])*UINT64_C(1099511628211);
        if(!(mask&((UINT32_C(1)<<26)-1))) {
            printf("{\"stage\":\"progress\",\"n\":%d,\"masks_done\":%u,\"total_masks\":%llu,\"seconds\":%.3f}\n",
                   n,mask+1,(unsigned long long)count,now()-start);
            fflush(stdout);
        }
    }
    double seconds=now()-start;
    uint64_t checked=0;
    if(audit)for(uint32_t mask=0;mask<count;mask++) {
        int p=__builtin_parity(mask&UINT32_C(0x55555555));
        for(int i=0;i<16;i++) {
            int gap=2*i+p;
            int expected=scalar(mask,gap);
            int got=((table[mask]>>i)&1)?1:((table[mask]>>(16+i))&1)?-1:0;
            if(got!=expected) {
                fprintf(stderr,"mismatch n%d mask%u gap%d got%d expected%d\n",n,mask,gap,got,expected);
                return 4;
            }
            ++checked;
        }
    }
    struct rusage usage;getrusage(RUSAGE_SELF,&usage);
    uint32_t last=table[count-1];
    int total=n*(n+1)/2;
    double proof_seconds=0;
    if(cert&&!(total%2)&&lookup(count-1,0)==0) {
        proof_seen=calloc(count,sizeof(*proof_seen));
        if(!proof_seen)return 3;
        double proof_start=now();
        proof(count-1,0,total,1);proof(count-1,0,total,0);
        proof_seconds=now()-proof_start;
        getrusage(RUSAGE_SELF,&usage);
    }
    char root_text[16];
    if(total%2)snprintf(root_text,sizeof(root_text),"null");
    else snprintf(root_text,sizeof(root_text),"%d",lookup(count-1,0));
    printf("{\"n\":%d,\"masks\":%llu,\"edges\":%llu,\"bytes\":%llu,"
           "\"seconds\":%.6f,\"edges_per_second\":%.3f,\"maxrss_kib\":%ld,"
           "\"audit_states\":%llu,\"original_gap0_present\":%s,"
           "\"original_root_value\":%s,\"last_word\":%u,\"all_draw_rows\":%llu,"
           "\"proof_ge\":%llu,\"proof_le\":%llu,\"proof_edges\":%llu,"
           "\"proof_seconds\":%.6f}\n",
           n,(unsigned long long)count,(unsigned long long)edges,
           (unsigned long long)(count*sizeof(*table)),seconds,edges/seconds,
           usage.ru_maxrss,(unsigned long long)checked,total%2?"false":"true",
           root_text,last,(unsigned long long)zero_rows,(unsigned long long)proof_ge,
           (unsigned long long)proof_le,(unsigned long long)proof_edges,proof_seconds);
    printf("{\"stage\":\"root_details\",\"n\":%d,\"rolling_fnv64\":\"%016llx\",\"opening_move_values\":[",
           n,(unsigned long long)checksum);
    if(!(total%2))for(int x=1;x<=n;x++) {
        if(x>1)putchar(',');
        printf("%d",-lookup((uint32_t)(count-1)^(UINT32_C(1)<<(x-1)),x));
    }
    puts("]}");fflush(stdout);
    free(proof_seen);free(table);
}
