#pragma once
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

typedef struct Pool Pool;
typedef struct { const Pool *origin; size_t slot; uint64_t generation; } Ticket;

// A ticket is a coordinate only. Its origin must still be alive.
Pool *create(void);
Ticket take(Pool *p, uint64_t value);
bool put(Pool *p, Ticket t);
uint64_t get(Pool *p, Ticket t);
void destroy(Pool *p);
