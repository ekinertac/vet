// Kernel binary-trees in C in its usual form: one `malloc` and one `free` for each node, and
// pointers instead of indexes. It gives the same numbers as main.c but does other work, because
// main.vet has one list for each tree. So this shows what the usual form costs and is no fair
// comparison of the languages. run.rs builds it as `c-malloc`.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct Node Node;

struct Node {
  Node *left, *right;
};

static Node *build(int64_t depth) {
  Node *node = malloc(sizeof *node);
  if (node == NULL) exit(1);
  if (depth == 0) {
    node->left = NULL;
    node->right = NULL;
    return node;
  }
  node->left = build(depth - 1);
  node->right = build(depth - 1);
  return node;
}

static int64_t count(const Node *node) {
  if (node->left == NULL) {
    return 1;
  }
  return 1 + count(node->left) + count(node->right);
}

static void drop(Node *node) {
  if (node->left != NULL) {
    drop(node->left);
    drop(node->right);
  }
  free(node);
}

// The nodes of a new tree with this depth, which is gone after this.
static int64_t count_new(int64_t depth) {
  Node *top = build(depth);
  int64_t found = count(top);
  drop(top);
  return found;
}

static void run(int64_t size) {
  int64_t most = size;
  if (most < 6) {
    most = 6;
  }
  printf("%lld\n", (long long)count_new(most + 1));
  Node *long_lived = build(most);
  int64_t depth = 4;
  int64_t trees = 1;
  for (int64_t i = 0; i < most; i++) {
    trees = trees * 2;
  }
  while (depth <= most) {
    int64_t sum = 0;
    for (int64_t i = 0; i < trees; i++) {
      sum = sum + count_new(depth);
    }
    printf("%lld\n%lld\n", (long long)trees, (long long)sum);
    depth = depth + 2;
    trees = trees / 4;
  }
  printf("%lld\n", (long long)count(long_lived));
  drop(long_lived);
}

int main(int argc, char **argv) {
  int64_t n = argc > 1 ? strtoll(argv[1], NULL, 10) : 16;
  if (argc > 2 || n < 1 || n > 24) {
    printf("usage: binary-trees [DEPTH]\n");
    return 2;
  }
  run(n);
  return 0;
}
