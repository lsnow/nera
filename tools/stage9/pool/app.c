#include "api.h"

int main(void) {
    Pool *p = create();
    Ticket a = take(p, 11);
    Ticket b = take(p, 30);
    bool returned = put(p, a);
    bool duplicate = put(p, a);
    Ticket c = take(p, 12);
    bool stale = put(p, a);
    uint64_t expired = get(p, a);
    uint64_t total = get(p, b) + get(p, c);
    destroy(p);
    if (duplicate || stale || !returned || expired != 0) return 0;
    if (a.slot != c.slot || a.generation >= c.generation) return 0;
    return (int)total;
}
