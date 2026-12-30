// Kernel spectral-norm in C: the same steps as main.vet, line for line. run.rs builds and compares
// them. `int64_t` and not `int`, because Vet has only 64-bit integers: with `int` this kernel is a
// different and faster program.
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

// The element of the matrix in row `i` and column `j`.
static double element(int64_t i, int64_t j) {
  return 1.0 / (double)((i + j) * (i + j + 1) / 2 + i + 1);
}

static void times_matrix(int64_t n, const double *v, double *out) {
  for (int64_t i = 0; i < n; i++) {
    double sum = 0.0;
    for (int64_t j = 0; j < n; j++) {
      sum = sum + element(i, j) * v[j];
    }
    out[i] = sum;
  }
}

static void times_turned_matrix(int64_t n, const double *v, double *out) {
  for (int64_t i = 0; i < n; i++) {
    double sum = 0.0;
    for (int64_t j = 0; j < n; j++) {
      sum = sum + element(j, i) * v[j];
    }
    out[i] = sum;
  }
}

static void times_both(int64_t n, const double *v, double *out, double *between) {
  times_matrix(n, v, between);
  times_turned_matrix(n, between, out);
}

static double *filled(int64_t n, double value) {
  double *out = malloc((size_t)n * sizeof *out);
  if (out == NULL) exit(1);
  for (int64_t i = 0; i < n; i++) {
    out[i] = value;
  }
  return out;
}

static double norm(int64_t n) {
  double *u = filled(n, 1.0);
  double *v = filled(n, 0.0);
  double *between = filled(n, 0.0);
  for (int64_t round = 0; round < 10; round++) {
    times_both(n, u, v, between);
    times_both(n, v, u, between);
  }
  double uv = 0.0, vv = 0.0;
  for (int64_t i = 0; i < n; i++) {
    uv = uv + u[i] * v[i];
    vv = vv + v[i] * v[i];
  }
  free(u);
  free(v);
  free(between);
  return sqrt(uv / vv);
}

int main(int argc, char **argv) {
  int64_t n = argc > 1 ? strtoll(argv[1], NULL, 10) : 2500;
  if (argc > 2 || n < 1 || n > 100000) {
    printf("usage: spectral-norm [SIZE]\n");
    return 2;
  }
  printf("%lld\n", (long long)(norm(n) * 1000000000.0));
  return 0;
}
