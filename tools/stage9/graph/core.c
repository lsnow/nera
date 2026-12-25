#include "api.h"
#include <assert.h>
#include <stdlib.h>

typedef struct Vertex Vertex;
struct Vertex { uint64_t value; Vertex *arc, *jump; };

static Vertex *vertex(uint64_t value) {
    Vertex *v = malloc(sizeof *v);
    if (!v) abort();
    *v = (Vertex){value, NULL, NULL};
    return v;
}

uint64_t walk(uint64_t rounds) {
    Vertex *a = vertex(10), *b = vertex(12), *c = vertex(20);
    a->arc = b;
    a->jump = c;
    b->arc = a;
    b->jump = c;
    c->arc = a;
    c->jump = b;
    uint64_t sum = 0;
    for (uint64_t i = 0; i < rounds; ++i) {
        assert(a->jump == c);
        assert(c->jump == b);
        assert(b->arc == a);
        sum = a->value + c->value + b->value;
    }
    a->jump = b;
    b->jump = a;
    free(c);
    assert(a->arc == b && a->jump == b);
    assert(b->arc == a && b->jump == a);
    a->arc = a->jump = NULL;
    b->arc = b->jump = NULL;
    assert(!a->arc && !a->jump && !b->arc && !b->jump);
    free(b);
    free(a);
    return sum;
}
