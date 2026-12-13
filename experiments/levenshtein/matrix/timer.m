#include <time.h>
static double ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC,&ts);
    return ts.tv_sec*1000.0 + ts.tv_nsec/1e6;
}
int main(int argc, char **argv) {
    NSAutoreleasePool *pool = [NSAutoreleasePool new];
    NSMutableArray *words = [NSMutableArray array];
    for (int i=1;i<argc;i++) [words addObject:[NSString stringWithUTF8String:argv[i]]];
    for (int run=0;run<4;run++) {
        NSAutoreleasePool *iteration = [NSAutoreleasePool new];
        double start = ms();
        NSInteger *out = malloc((argc-1)*(argc-2)/2*sizeof(NSInteger));
        int n=0;
        for (int i=0;i<argc-1;i++)
            for (int j=i+1;j<argc-1;j++)
                out[n++] = levenshteinDistance([words objectAtIndex:i],[words objectAtIndex:j]);
        double elapsed = ms()-start;
        long sum=0;
        for (int i=0;i<n;i++) sum+=out[i];
        printf("%f %ld\n",elapsed,sum);
        free(out);
        [iteration drain];
    }
    [pool drain];
}
