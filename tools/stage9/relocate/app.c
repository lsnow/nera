#include "api.h"

int main(void) {
    List left = create(), right = empty();
    Node *item = take(&left, 42);
    if (!item) {
        destroy(left);
        destroy(right);
        return 0;
    }
    insert(&right, item);
    Node *another = take(&left, 42);
    if (another) {
        release(another);
        destroy(left);
        destroy(right);
        return 2;
    }
    destroy(left);
    Node *again = take(&right, 42);
    if (!again) {
        destroy(right);
        return 1;
    }
    release(again);
    return destroy(right);
}
