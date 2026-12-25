#include "api.h"
#include <assert.h>
#include <stdlib.h>

struct Node { Node *prev, *next; uint64_t key; };

static Node *node(uint64_t key) {
    Node *n = malloc(sizeof *n);
    if (!n) abort();
    *n = (Node){NULL, NULL, key};
    return n;
}

List empty(void) {
    Node *head = node(0), *tail = node(0);
    head->next = tail;
    tail->prev = head;
    return (List){head};
}

List create(void) {
    Node *head = node(0), *tail = node(0);
    Node *first = node(11), *second = node(42);
    head->next = first;
    first->prev = head;
    first->next = second;
    second->prev = first;
    second->next = tail;
    tail->prev = second;
    return (List){head};
}

Node *take(List *list, uint64_t key) {
    Node *left = list->head;
    while (left->next->next) {
        Node *x = left->next, *right = x->next;
        assert(x->prev == left && right->prev == x);
        if (x->key == key) {
            left->next = right;
            right->prev = left;
            x->prev = x->next = NULL;
            return x;
        }
        left = x;
    }
    return NULL;
}

void insert(List *list, Node *x) {
    Node *head = list->head, *next = head->next;
    assert(!x->prev && !x->next);
    x->prev = head;
    x->next = next;
    next->prev = x;
    head->next = x;
}

void release(Node *member) { free(member); }

int destroy(List list) {
    Node *p = list.head;
    while (p) {
        Node *next = p->next;
        free(p);
        p = next;
    }
    return 42;
}
