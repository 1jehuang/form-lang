// Two generated kernels, same addresses, alternating batch order.
#define main fixture_main
#include "../bench.cpp"
#undef main
extern "C" bool before_utf8(const char *,size_t);

static void pair_test(const char *tag, const std::string &s, int count) {
    bool ok = check(s);
    Fn functions[] = {before_utf8,form_utf8};
    std::vector<double> samples[2];
    using Clock = std::chrono::steady_clock;
    for(int i=0;i<10;++i) for(int j : {0,1}) {
        int k = j ^ (i&1);
        unsigned valid=0;
        auto start=Clock::now();
        for(int r=0;r<count;++r) valid += functions[k](s.data(),s.size());
        double ns=std::chrono::duration<double,std::nano>(Clock::now()-start).count()/count;
        if(valid != unsigned(count*ok)) std::abort();
        if(i>=2) samples[k].push_back(ns);
    }
    for(auto &v:samples) std::sort(v.begin(),v.end());
    auto median = [&](int k){return (samples[k][3]+samples[k][4])/2;};
    printf("%-14s %7zu %10.2f %10.2f %6.3f\n",tag,s.size(),median(0),median(1),median(0)/median(1));
}
int main(int argc,char**) {
    test();
    puts("case             bytes  before_ns   after_ns  ratio");
    auto large=corpus("Grüße 東京 🌏! ",1<<20);
    pair_test("dense",large,16);
    pair_test("dense-L1",corpus("Grüße 東京 🌏! ",16384),600);
    if(argc>1) return 0;
    for(size_t n : {1,3,7,8,12,16,23,31,32,47,64,127,256,1024}) {
        pair_test("ascii",std::string(n,'x'),20000);
        if(n>=2) pair_test("mixed",n<10 ? corpus("é",n) : corpus("é漢🙂z",n),20000);
    }
    pair_test("sparse",corpus("é"+std::string(4094,'a'),1<<20),16);
    pair_test("ascii",std::string(1<<20,'x'),16);
    large[127]=char(255);
    pair_test("early-invalid",large,32);
}
