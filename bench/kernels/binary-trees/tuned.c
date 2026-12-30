// Kernel binary-trees in C with the list of main.c in the form that the compiler of Vet writes: `cap`
// before `a`, growth in a separate function, a `restrict` pointer, and growth marked as rare. So it
// shows how much of the lead of Vet over main.c comes from this form and not from the language.
// Everything outside of `Nodes`, `grow` and `push` is the same as in main.c. run.rs builds both.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct {
  int64_t left, right;
} Node;

typedef struct {
  int64_t cap;
  Node *a;
  int64_t len;
} Nodes;

static __attribute__((noinline)) Nodes grow(Nodes nodes) {
  nodes.cap = nodes.cap == 0 ? 4 : nodes.cap * 2;
  nodes.a = realloc(nodes.a, (size_t)nodes.cap * sizeof *nodes.a);
  if (nodes.a == NULL) exit(1);
  return nodes;
}

static void push(Nodes *restrict nodes, Node node) {
  if (__builtin_expect(nodes->len == nodes->cap, 0)) *nodes = grow(*nodes);
  nodes->a[nodes->len] = node;
  nodes->len += 1;
}

// Adds a tree with this depth to `nodes`, the children before their node. The result is the index
// of its top node. A node without children has the index -1 twice.
static int64_t build(Nodes *nodes, int64_t depth) {
  if (depth == 0) {
    push(nodes, (Node){-1, -1});
    return nodes->len - 1;
  }
  int64_t left = build(nodes, depth - 1);
  int64_t right = build(nodes, depth - 1);
  push(nodes, (Node){left, right});
  return nodes->len - 1;
}

static int64_t count(const Nodes *nodes, int64_t top) {
  Node node = nodes->a[top];
  if (node.left < 0) {
    return 1;
  }
  return 1 + count(nodes, node.left) + count(nodes, node.right);
}

// The nodes of a new tree with this depth, which is gone after this.
static int64_t count_new(int64_t depth) {
  Nodes nodes = {0, NULL, 0};
  int64_t top = build(&nodes, depth);
  int64_t found = count(&nodes, top);
  free(nodes.a);
  return found;
}

static void run(int64_t size) {
  int64_t most = size;
  if (most < 6) {
    most = 6;
  }
  printf("%lld\n", (long long)count_new(most + 1));
  Nodes long_lived = {0, NULL, 0};
  int64_t top = build(&long_lived, most);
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
  printf("%lld\n", (long long)count(&long_lived, top));
  free(long_lived.a);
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
