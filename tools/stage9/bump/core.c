#include "api.h"
#include <stdlib.h>

struct Small { size_t used; uint64_t words[4]; };
struct Large { size_t used; uint64_t words[8]; };

Small *create(void) {
    Small *p = calloc(1, sizeof *p);
    if (!p) abort();
    return p;
}

static View grant(uint64_t *words, size_t *used, size_t capacity, size_t n) {
    size_t start = *used;
    if (n > capacity - start) return (View){words, 0};
    *used += n;
    View view = {words + start, n};
    if (start) (void)words[0];
    return view;
}

View reserve(Small *p, size_t n) {
    return grant(p->words, &p->used, 4, n);
}

Large *grow(Small *p) {
    Large *q = calloc(1, sizeof *q);
    if (!q) abort();
    for (size_t i = 0; i < 4; ++i) q->words[i] = p->words[i];
    q->used = p->used;
    free(p);
    return q;
}

View allocate(Large *p, size_t n) {
    return grant(p->words, &p->used, 8, n);
}

void reset(Large *p) { p->used = 0; }
void release(Large *p) { free(p); }
