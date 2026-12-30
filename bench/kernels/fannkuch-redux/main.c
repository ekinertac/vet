// Kernel fannkuch-redux in C: the same steps as main.vet, line for line. run.rs builds and compares
// them. `int64_t` and not `int`, because Vet has only 64-bit integers.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct {
  int64_t a[16];
} Numbers;

typedef struct {
  int64_t checksum, most;
} Answer;

// Reverses the first `numbers[0] + 1` elements until the first one is 0. Counts the turns.
static int64_t turns(const Numbers *order) {
  Numbers numbers = *order;
  int64_t count = 0;
  int64_t first = numbers.a[0];
  while (first != 0) {
    int64_t low = 0;
    int64_t high = first;
    while (low < high) {
      int64_t kept = numbers.a[low];
      numbers.a[low] = numbers.a[high];
      numbers.a[high] = kept;
      low = low + 1;
      high = high - 1;
    }
    count = count + 1;
    first = numbers.a[0];
  }
  return count;
}

static Answer fannkuch(int64_t n) {
  Numbers order = {{0}}, left = {{0}};
  for (int64_t i = 0; i < 16; i++) {
    order.a[i] = i;
  }
  int64_t checksum = 0, most = 0, number = 0;
  int64_t r = n;
  for (;;) {
    while (r != 1) {
      left.a[r - 1] = r;
      r = r - 1;
    }
    int64_t count = turns(&order);
    if (count > most) {
      most = count;
    }
    if (number % 2 == 0) {
      checksum = checksum + count;
    } else {
      checksum = checksum - count;
    }
    // The next order: turns the first r + 1 elements by one place.
    for (;;) {
      if (r == n) {
        return (Answer){checksum, most};
      }
      int64_t first = order.a[0];
      for (int64_t i = 0; i < r; i++) {
        order.a[i] = order.a[i + 1];
      }
      order.a[r] = first;
      left.a[r] = left.a[r] - 1;
      if (left.a[r] > 0) {
        break;
      }
      r = r + 1;
    }
    number = number + 1;
  }
}

int main(int argc, char **argv) {
  int64_t n = argc > 1 ? strtoll(argv[1], NULL, 10) : 10;
  if (argc > 2 || n < 2 || n > 12) {
    printf("usage: fannkuch-redux [SIZE]\n");
    return 2;
  }
  Answer answer = fannkuch(n);
  printf("%lld\n%lld\n", (long long)answer.checksum, (long long)answer.most);
  return 0;
}
