#include "api.h"

static int seed(Small *p) {
    View v = reserve(p, 2);
    if (v.len != 2) return 0;
    v.data[0] = 12;
    v.data[1] = 30;
    return 1;
}

static int extend(Large *p) {
    View v = allocate(p, 6);
    if (v.len != 6) return 0;
    v.data[5] = 7;
    return 1;
}

static uint64_t inspect(Large *p) {
    View v = allocate(p, 8);
    return v.len == 8 ? v.data[0] + v.data[1] + v.data[7] : 0;
}

int main(void) {
    Small *small = create();
    int a = seed(small);
    Large *large = grow(small);
    int b = extend(large);
    reset(large);
    uint64_t sum = inspect(large);
    release(large);
    return a && b ? (int)sum : 0;
}
