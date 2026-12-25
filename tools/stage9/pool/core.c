#include "api.h"
#include <assert.h>
#include <stdlib.h>

struct Pool {
    size_t head, next[2]; // 2 = end, 3 = occupied
    uint64_t generation[2], words[2];
    bool ready;
};

Pool *create(void) {
    Pool *p = malloc(sizeof *p);
    if (!p) abort();
    p->head = 0;
    p->next[0] = 1;
    p->next[1] = 2;
    p->generation[0] = p->generation[1] = 0;
    p->ready = false;
    return p;
}

Ticket take(Pool *p, uint64_t value) {
    size_t i = p->head;
    if (i >= 2 || p->generation[i] == UINT64_MAX) return (Ticket){p, 2, 0};
    p->head = p->next[i];
    p->next[i] = 3;
    if (!p->ready) {
        p->words[0] = p->words[1] = 0;
        p->ready = true;
    }
    p->words[i] = value;
    return (Ticket){p, i, ++p->generation[i]};
}

static bool occupied(Pool *p, Ticket t) {
    return p == t.origin && t.slot < 2 && p->next[t.slot] == 3;
}

bool put(Pool *p, Ticket t) {
    if (!occupied(p, t) || p->generation[t.slot] != t.generation) return false;
    p->next[t.slot] = p->head;
    p->head = t.slot;
    return true;
}

uint64_t get(Pool *p, Ticket t) {
    if (!occupied(p, t) || !p->ready) return 0;
    if (p->generation[t.slot] == t.generation) {
        assert(p->generation[t.slot] == t.generation);
        return p->words[t.slot];
    }
    return 0;
}

void destroy(Pool *p) { free(p); }
