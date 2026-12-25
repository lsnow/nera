#pragma once
#include <stddef.h>
#include <stdint.h>

typedef struct Small Small;
typedef struct Large Large;
typedef struct { uint64_t *data; size_t len; } View;

// Views are exclusive and expire before the next operation on their arena.
Small *create(void);
View reserve(Small *arena, size_t count);
Large *grow(Small *arena); // consumes the original allocation
View allocate(Large *arena, size_t count);
void reset(Large *arena);
void release(Large *arena);
