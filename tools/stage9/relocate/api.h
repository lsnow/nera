#pragma once
#include <stdint.h>

typedef struct Node Node;
typedef struct { Node *head; } List;

// Lists own their entire spine and must not be copied. A non-null take
// result is a detached allocation; insert or release it exactly once.
List create(void);
List empty(void);
Node *take(List *list, uint64_t key);
void insert(List *list, Node *member);
void release(Node *member);
int destroy(List list);
