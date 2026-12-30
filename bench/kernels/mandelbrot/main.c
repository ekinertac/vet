// Kernel mandelbrot in C: the same steps as main.vet, line for line. run.rs builds and compares
// them. Prints the number of points in the set and a checksum, because Vet cannot print a bitmap.
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

// Whether the point stays near zero for 50 steps.
static bool is_inside(double cx, double cy) {
  double x = 0.0, y = 0.0, xx = 0.0, yy = 0.0;
  for (int64_t step = 0; step < 50; step++) {
    y = 2.0 * x * y + cy;
    x = xx - yy + cx;
    xx = x * x;
    yy = y * y;
    if (xx + yy > 4.0) {
      return false;
    }
  }
  return true;
}

static void draw(int64_t size) {
  int64_t inside = 0, checksum = 0;
  for (int64_t row = 0; row < size; row++) {
    double cy = 2.0 * (double)row / (double)size - 1.0;
    int64_t bits = 0;
    for (int64_t column = 0; column < size; column++) {
      double cx = 2.0 * (double)column / (double)size - 1.5;
      bits = bits * 2;
      if (is_inside(cx, cy)) {
        bits = bits + 1;
        inside = inside + 1;
      }
      if (column % 8 == 7 || column == size - 1) {
        checksum = (checksum * 31 + bits) % 1000000007;
        bits = 0;
      }
    }
  }
  printf("%lld\n%lld\n", (long long)inside, (long long)checksum);
}

int main(int argc, char **argv) {
  int64_t n = argc > 1 ? strtoll(argv[1], NULL, 10) : 4000;
  if (argc > 2 || n < 1 || n > 100000) {
    printf("usage: mandelbrot [SIZE]\n");
    return 2;
  }
  draw(n);
  return 0;
}
