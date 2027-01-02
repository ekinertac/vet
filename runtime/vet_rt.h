// C runtime of Vet programs: checked arithmetic, buffered output, bug reports, memory,
// the functions of Text, the checks of lists, the arguments and the input of `main`, `wait_byte`
// with the terminal, and the large stack with its overflow check.
//
// Used by: `src/emit_c.rs`, which puts this whole file in front of the C code it
// writes. So generated C is one file that needs only Clang.
// Depends on: the C library and POSIX. Clang only, because of the builtins.
//
// Constraints:
// - Results and texts must be the same as in the interpreter: `src/interp.rs` for
//   the operations, `src/value.rs` for the text of a float and of a Text in a report.
// - No undefined behaviour. A check comes before each operation that could have it.
// - Names here start with `vet_`. Names of the user start with `v_`, or with `v`
//   and a digit, so they never meet.
// - A function that stops the program is cold and is never inlined. Then a check
//   costs one branch in the hot code and nothing else.
// - Output does not use `stdio`, because the signal handler must be able to write
//   what is in the buffer.
// - After the start, the program ends only through `vet_end`, or with a signal after
//   `vet_restore`. Else the terminal stays without an echo.

#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <math.h>
#include <poll.h>
#include <pthread.h>
#include <signal.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/random.h>
#include <sys/select.h>
#include <sys/stat.h>
#include <sys/ucontext.h>
#include <termios.h>
#include <time.h>
#include <unistd.h>

// A program can leave functions, variables and parts of this file unused, and it
// can have a function that always calls itself. Both are legal in Vet.
#pragma clang diagnostic ignored "-Wunused"
#pragma clang diagnostic ignored "-Winfinite-recursion"
// The text of a `vet_str` can be a C literal, which is made of `char`, or the bytes
// of a Text. Both are bytes, so a cast at each literal would say nothing.
#pragma clang diagnostic ignored "-Wpointer-sign"

#define VET_INLINE static inline __attribute__((always_inline))
#define VET_STOP static __attribute__((cold, noinline, noreturn))
// For a way that is rare but not the end: see `vet_grow_text`.
#define VET_APART __attribute__((noinline))

// ---------------------------------------------------------------- output

// With a size, because a text literal can hold a zero byte. This is also how a program
// looks at a Text that another variable owns.
typedef struct {
  const uint8_t *text;
  size_t size;
} vet_str;

static char vet_out[1 << 16];
static size_t vet_out_used;
// A person who watches a terminal wants to see each line at once.
static bool vet_out_by_line;

static bool vet_write(int fd, const char *text, size_t size) {
  while (size > 0) {
    ssize_t n = write(fd, text, size);
    if (n >= 0) {
      text += n;
      size -= (size_t)n;
    } else if (errno == EAGAIN) {
      // The reader made the pipe non-blocking and is slow.
      struct pollfd wait = {fd, POLLOUT, 0};
      poll(&wait, 1, -1);
    } else if (errno != EINTR) {
      return false;
    }
  }
  return true;
}

// The result of `main`, once it is known.
static int vet_exit_code;

// The settings of the terminal before the first `wait_byte`, and whether they must come back.
static struct termios vet_before;
static volatile sig_atomic_t vet_is_changed;

// Has the output space now? `select`, because `poll` refuses some terminals on macOS.
static bool vet_has_space(void) {
  fd_set output;
  FD_ZERO(&output);
  FD_SET(1, &output);
  struct timeval now = {0, 0};
  return select(2, NULL, &output, NULL, &now) == 1;
}

// Makes the terminal as it was, at each way out. After a signal (`is_stop`), it never waits for
// somebody who reads the output: then the program could not be ended.
static __attribute__((cold)) void vet_restore(bool is_stop) {
  if (!vet_is_changed) return;
  // In the background, the system would stop the program here.
  signal(SIGTTOU, SIG_IGN);
  tcsetattr(0, TCSANOW, &vet_before);
  // A program that draws cannot clean up after Ctrl-C or a bug, and a report on the second
  // screen would disappear with it. So: show what was drawn in part, normal colors, no marks
  // around pasted text, the cursor, and the first screen. The last one also moves the cursor to
  // the place that was kept, so the place is kept again before it. Then nothing moves if this is
  // the first screen.
  static const char clean[] = "\033[?2026l\033[0m\033[?2004l\033[?25h\0337\033[?1049l";
  // A terminal that is slow or that nobody reads is full. What it did not read yet goes, which
  // is a part of an old picture, and then there is space.
  if (is_stop && vet_out_by_line && !vet_has_space()) tcflush(1, TCOFLUSH);
  if (vet_out_by_line && (!is_stop || vet_has_space())) vet_write(1, clean, sizeof clean - 1);
  // Only now, because a signal can come before, and then its handler must do it.
  vet_is_changed = 0;
}

VET_STOP void vet_end(int code) {
  vet_restore(false);
  _exit(code);
}

// Without a reader there is nothing left to do, so the program ends quietly, as if
// it had finished. Any other failure, such as a full disk or a closed output, loses data that
// somebody can still want. After the end of
// `main` its exit code counts, so a short output ends in the same way with and without a
// reader.
static __attribute__((cold, noinline)) void vet_flush(void) {
  size_t used = vet_out_used;
  vet_out_used = 0;
  if (vet_write(1, vet_out, used)) return;
  if (errno == EPIPE) vet_end(vet_exit_code);
  const char *why = strerror(errno);
  vet_restore(false);
  vet_write(2, "vet: cannot write the output: ", 30);
  vet_write(2, why, strlen(why));
  vet_write(2, "\n", 1);
  vet_end(1);
}

static void vet_print_text(const char *text, size_t size) {
  while (size > sizeof vet_out - vet_out_used) {
    size_t part = sizeof vet_out - vet_out_used;
    memcpy(vet_out + vet_out_used, text, part);
    vet_out_used += part;
    text += part;
    size -= part;
    vet_flush();
  }
  memcpy(vet_out + vet_out_used, text, size);
  vet_out_used += size;
  if (vet_out_by_line) vet_flush();
}

// Room for the lowest Int and a line end. A report shows only the first characters of
// a text, as many as `SHOWN_CHARACTERS` in `src/value.rs`.
enum { VET_INT_TEXT = 24, VET_FLOAT_TEXT = 40, VET_SHOWN_CHARACTERS = 60 };

// Writes to the end of `buffer`, which has VET_INT_TEXT bytes.
static vet_str vet_int_text(int64_t n, char *buffer) {
  char *end = buffer + VET_INT_TEXT, *at = end;
  uint64_t rest = n < 0 ? 0 - (uint64_t)n : (uint64_t)n;
  do {
    *--at = (char)('0' + rest % 10);
    rest /= 10;
  } while (rest > 0);
  if (n < 0) *--at = '-';
  return (vet_str){at, (size_t)(end - at)};
}

static bool vet_reads_back(double f, int digits, char *text, size_t size) {
  snprintf(text, size, "%.*e", digits, f);
  return strtod(text, NULL) == f;
}

// The same text as `float_text` in `src/value.rs`, which explains the format.
static vet_str vet_float_text(double f, char *out) {
  if (f != f) return (vet_str){"nan", 3};
  if (isinf(f)) return f > 0 ? (vet_str){"inf", 3} : (vet_str){"-inf", 4};
  char text[32];
  int part;
  // The fewest digits that read back. More digits are never farther from `f`, so a
  // binary search finds them. A power of two is the exception: the next float below
  // it is nearer than the one above, so there each length needs its own test.
  int digits = 0;
  if (fabs(frexp(f, &part)) == 0.5) {
    while (digits < 16 && !vet_reads_back(f, digits, text, sizeof text)) digits++;
  } else {
    int high = 16;
    while (digits < high) {
      int middle = (digits + high) / 2;
      if (vet_reads_back(f, middle, text, sizeof text)) high = middle;
      else digits = middle + 1;
    }
  }
  snprintf(text, sizeof text, "%.*e", digits, f);
  char *in = text, *at = out;
  if (*in == '-') *at++ = *in++;
  char *e = strchr(in, 'e');
  int exponent = atoi(e + 1);
  if (exponent < -5 || exponent > 16) {
    memcpy(at, in, (size_t)(e - in));
    at += e - in;
    at += snprintf(at, 8, "e%d", exponent);
    return (vet_str){out, (size_t)(at - out)};
  }
  // `1.25e1` has the digits 125 and the point after two of them.
  if (exponent < 0) {
    *at++ = '0';
    *at++ = '.';
    for (int i = -1; i > exponent; i--) *at++ = '0';
  }
  int place = 0;
  for (; in < e; in++) {
    if (*in == '.') continue;
    if (exponent >= 0 && place == exponent + 1) *at++ = '.';
    *at++ = *in;
    place++;
  }
  if (exponent >= 0 && place <= exponent + 1) {
    for (; place < exponent + 1; place++) *at++ = '0';
    *at++ = '.';
    *at++ = '0';
  }
  return (vet_str){out, (size_t)(at - out)};
}

static void vet_print_line(vet_str line) {
  char text[VET_FLOAT_TEXT + 1];
  memcpy(text, line.text, line.size);
  text[line.size] = '\n';
  vet_print_text(text, line.size + 1);
}

// `write`. On a terminal the text appears at once, so that a person sees the progress of a
// long run: its points or numbers have no line end.
static void vet_part_str(vet_str s) {
  vet_print_text(s.text, s.size);
}

static void vet_error_str(vet_str s);

// The functions `vet_print_int`, `vet_part_int`, `vet_error_int` and so on: one group for
// each of `print`, `write` and `print_error`. `to` gets the text of the value.
#define VET_PRINTS(group, to) \
  static void vet_##group##_int(int64_t n) { \
    char text[VET_INT_TEXT]; \
    to(vet_int_text(n, text)); \
  } \
  static void vet_##group##_float(double f) { \
    char text[VET_FLOAT_TEXT]; \
    to(vet_float_text(f, text)); \
  } \
  static void vet_##group##_bool(bool b) { \
    to(b ? (vet_str){"true", 4} : (vet_str){"false", 5}); \
  }

VET_PRINTS(print, vet_print_line)
VET_PRINTS(part, vet_part_str)
VET_PRINTS(error, vet_error_str)

// ---------------------------------------------------------------- bug reports

// The fixed parts of the report of one operation, made by the compiler. A report is
// `head`, sometimes a number and `tail`, the values, and `end`. A name is a whole
// start of a line, `  value     n = `, and is empty for a literal.
typedef struct {
  vet_str head, tail, name_a, name_b, end;
} vet_site;

static char vet_err_text[4096];
static size_t vet_err_used;

static void vet_err_flush(void) {
  vet_write(2, vet_err_text, vet_err_used);
  vet_err_used = 0;
}

static void vet_err(const char *text, size_t size) {
  while (size > 0) {
    if (vet_err_used == sizeof vet_err_text) vet_err_flush();
    size_t room = sizeof vet_err_text - vet_err_used;
    size_t part = size < room ? size : room;
    memcpy(vet_err_text + vet_err_used, text, part);
    vet_err_used += part;
    text += part;
    size -= part;
  }
}

// A function that can call itself, maybe through others, with the end of its R006
// report. `name` is the name in C.
typedef struct {
  const char *name;
  vet_str end;
} vet_recursive;

#ifdef VET_QUICK
// The number of a line would change the code of all later functions when a line is added. So in
// a quick build the texts of the reports have a mark: the byte 1 three times, the name of a
// group of functions, and a number that counts from the first line of the group.
// `src/parts.rs` writes the marks and a table for each file, so a change in one file changes
// nothing in another one. No other text of a report has the byte 1, but a text of `print_error`
// can have it.
enum { VET_GROUP_NAME = 16 };
typedef struct {
  const char *name;
  int64_t line;
} vet_group;
typedef struct {
  const vet_group *groups;
  size_t group_count;
  const vet_recursive *recursives;
  size_t recursive_count;
} vet_table;
extern const vet_table *const vet_tables[];
extern const size_t vet_table_count;
static bool vet_is_report;

static void vet_err_int(int64_t n);

static void vet_err_str(vet_str s) {
  size_t from = 0, at = 0;
  while (vet_is_report && at < s.size) {
    if (s.text[at] != 1) {
      at++;
      continue;
    }
    vet_err(s.text + from, at - from);
    const uint8_t *name = s.text + at + 3;
    int64_t line = 0;
    for (size_t file = 0; file < vet_table_count; file++) {
      const vet_table *table = vet_tables[file];
      for (size_t i = 0; i < table->group_count; i++) {
        if (memcmp(table->groups[i].name, name, VET_GROUP_NAME) == 0) line = table->groups[i].line;
      }
    }
    int64_t more = 0;
    for (at += 3 + VET_GROUP_NAME; at < s.size && s.text[at] >= '0' && s.text[at] <= '9'; at++) more = more * 10 + (s.text[at] - '0');
    vet_err_int(line + more);
    from = at;
  }
  vet_err(s.text + from, s.size - from);
}
#else
static void vet_err_str(vet_str s) {
  vet_err(s.text, s.size);
}
#endif

static void vet_err_int(int64_t n) {
  char text[VET_INT_TEXT];
  vet_err_str(vet_int_text(n, text));
}

static void vet_err_float(double f) {
  char text[VET_FLOAT_TEXT];
  vet_err_str(vet_float_text(f, text));
}

static void vet_err_bool(bool b) {
  if (b) vet_err("true", 4);
  else vet_err("false", 5);
}

// `print_error`. The output before it goes out first, because both can go to the same
// terminal or file, and a reader must see the order of the program. Nobody can hear that the
// standard error is closed or full, so then the text is lost and the program goes on.
static void vet_error_str(vet_str s) {
  if (vet_out_used > 0) vet_flush();
  vet_err_str(s);
  vet_err("\n", 1);
  vet_err_flush();
}

// The output comes first, so a reader sees what the program did before the bug. It
// does not matter here whether anybody reads it.
static void vet_bug_begin(vet_str head) {
  vet_write(1, vet_out, vet_out_used);
  vet_out_used = 0;
  vet_restore(false);
#ifdef VET_QUICK
  vet_is_report = true;
#endif
  vet_err_str(head);
}

VET_STOP void vet_bug_end(vet_str end) {
  vet_err_str(end);
  vet_err_flush();
  vet_end(101);
}

VET_STOP void vet_bug_ints(const vet_site *site, int64_t a, int64_t b) {
  vet_bug_begin(site->head);
  if (site->name_a.size > 0) {
    vet_err_str(site->name_a);
    vet_err_int(a);
    vet_err("\n", 1);
  }
  if (site->name_b.size > 0) {
    vet_err_str(site->name_b);
    vet_err_int(b);
    vet_err("\n", 1);
  }
  vet_bug_end(site->end);
}

VET_STOP void vet_bug_index(const vet_site *site, int64_t index) {
  vet_bug_begin(site->head);
  vet_err_int(index);
  vet_err_str(site->tail);
  if (site->name_a.size > 0) {
    vet_err_str(site->name_a);
    vet_err_int(index);
    vet_err("\n", 1);
  }
  vet_bug_end(site->end);
}

VET_STOP void vet_bug_to_int(const vet_site *site, double f) {
  vet_bug_begin(site->head);
  vet_err_float(f);
  vet_err_str(site->tail);
  if (site->name_a.size > 0) {
    vet_err_str(site->name_a);
    vet_err_float(f);
    vet_err("\n", 1);
  }
  vet_bug_end(site->end);
}

// A place that the checks of the compiler make unreachable.
VET_STOP void vet_never(void) {
  vet_flush();
  vet_restore(false);
  vet_write(2, "vet: internal error: the program left its code\n", 47);
  abort();
}

// How many numbers the text of one value may still show, see `write_value` in
// `src/value.rs`.
static void vet_shown(int *left) {
  if (*left > 0) *left -= 1;
}

// ---------------------------------------------------------------- operations

// These are functions and not C operators in the generated code, because Clang
// warns about operators such as `x == x` and `1 / 0`, which are legal in Vet.

#define VET_RARE(condition) __builtin_expect((condition), 0)

VET_INLINE int64_t vet_add(int64_t a, int64_t b, const vet_site *site) {
  int64_t r;
  if (VET_RARE(__builtin_add_overflow(a, b, &r))) vet_bug_ints(site, a, b);
  return r;
}

VET_INLINE int64_t vet_sub(int64_t a, int64_t b, const vet_site *site) {
  int64_t r;
  if (VET_RARE(__builtin_sub_overflow(a, b, &r))) vet_bug_ints(site, a, b);
  return r;
}

VET_INLINE int64_t vet_mul(int64_t a, int64_t b, const vet_site *site) {
  int64_t r;
  if (VET_RARE(__builtin_mul_overflow(a, b, &r))) vet_bug_ints(site, a, b);
  return r;
}

VET_INLINE int64_t vet_neg(int64_t a, const vet_site *site) {
  if (VET_RARE(a == INT64_MIN)) vet_bug_ints(site, a, 0);
  return -a;
}

VET_INLINE void vet_check_div(int64_t a, int64_t b, const vet_site *zero, const vet_site *overflow) {
  if (VET_RARE(b == 0)) vet_bug_ints(zero, a, b);
  if (VET_RARE(b == -1 && a == INT64_MIN)) vet_bug_ints(overflow, a, b);
}

VET_INLINE int64_t vet_div(int64_t a, int64_t b, const vet_site *zero, const vet_site *overflow) {
  vet_check_div(a, b, zero, overflow);
  return a / b;
}

VET_INLINE int64_t vet_rem(int64_t a, int64_t b, const vet_site *zero, const vet_site *overflow) {
  vet_check_div(a, b, zero, overflow);
  return a % b;
}

VET_INLINE int64_t vet_index(int64_t index, int64_t len, const vet_site *site) {
  if (VET_RARE((uint64_t)index >= (uint64_t)len)) vet_bug_index(site, index);
  return index;
}

VET_INLINE int64_t vet_to_int(double f, const vet_site *site) {
  // 2^63 is a double and the highest Int is not. A nan fails both tests.
  if (VET_RARE(!(f >= -0x1p63 && f < 0x1p63))) vet_bug_to_int(site, f);
  return (int64_t)f;
}

VET_INLINE bool vet_eq_int(int64_t a, int64_t b) { return a == b; }
VET_INLINE bool vet_ne_int(int64_t a, int64_t b) { return a != b; }
VET_INLINE bool vet_lt_int(int64_t a, int64_t b) { return a < b; }
VET_INLINE bool vet_le_int(int64_t a, int64_t b) { return a <= b; }
VET_INLINE bool vet_gt_int(int64_t a, int64_t b) { return a > b; }
VET_INLINE bool vet_ge_int(int64_t a, int64_t b) { return a >= b; }
VET_INLINE bool vet_eq_float(double a, double b) { return a == b; }
VET_INLINE bool vet_ne_float(double a, double b) { return a != b; }
VET_INLINE bool vet_lt_float(double a, double b) { return a < b; }
VET_INLINE bool vet_le_float(double a, double b) { return a <= b; }
VET_INLINE bool vet_gt_float(double a, double b) { return a > b; }
VET_INLINE bool vet_ge_float(double a, double b) { return a >= b; }
VET_INLINE bool vet_eq_bool(bool a, bool b) { return a == b; }
VET_INLINE bool vet_ne_bool(bool a, bool b) { return a != b; }

// ---------------------------------------------------------------- memory

// All memory of a program goes through `vet_alloc` and `vet_free`. With `-DVET_COUNT`
// they count the blocks that live, and `vet_thread` looks at the count at the end.
// Apple Clang has no leak sanitizer, so the tests use this. `vet_len` then also stops
// the program for a length that cannot be. `-DVET_LIMIT=N` refuses
// blocks of more than N bytes, to test R008.
#ifdef VET_COUNT
static int64_t vet_blocks;
#define VET_BLOCKS(n) (vet_blocks += (n))
#else
#define VET_BLOCKS(n) ((void)0)
#endif

// An empty value points here and never to NULL, because C forbids calculations and
// `memcpy` with NULL. The alignment is right for elements of each type.
static _Alignas(16) uint8_t vet_empty[16];

VET_STOP void vet_bug_memory(const vet_site *site) {
  vet_bug_begin(site->head);
  vet_bug_end(site->end);
}

// No block is larger. Today's processors cannot address so much, so `malloc` would refuse
// it too, and no program loses anything. `vet_len` depends on this limit.
#define VET_MOST_BYTES ((size_t)1 << 60)
_Static_assert(sizeof(size_t) == 8, "VET_MOST_BYTES needs a size_t of 64 bits");

VET_INLINE bool vet_is_refused(size_t size) {
#ifdef VET_LIMIT
  if (size > VET_LIMIT) return true;
#endif
  return size > VET_MOST_BYTES;
}

// The `len` of a list or a text. An element has at least one byte, so `len` is at most
// VET_MOST_BYTES, and Clang does not know that by itself. With it, Clang can prove that `i + 1` or
// `i + j` cannot overflow for indexes below a length, and removes those checks. The check stays
// wherever this proof does not work.
//
// For a wrong `len` the program would have undefined behaviour. So a `len` may only count elements
// that are in memory:
// - in a block from `vet_alloc` or `vet_grow`, which refuse more bytes,
// - in a literal, in `vet_empty` or in another array of this program,
// - in an argument of the program, which the system has put into memory,
// - in a part of one of these, after the check that both ends are inside and in order.
// The sanitizers do not look at `__builtin_assume`, so the tests, which have `-DVET_COUNT`, stop here.
VET_INLINE int64_t vet_len(int64_t len) {
#ifdef VET_COUNT
  if (len < 0 || len > (int64_t)VET_MOST_BYTES) abort();
#endif
  __builtin_assume(len >= 0 && len <= (int64_t)VET_MOST_BYTES);
  return len;
}

static void *vet_alloc(size_t size, const vet_site *site) {
  void *memory = vet_is_refused(size) ? NULL : malloc(size);
  if (VET_RARE(memory == NULL)) vet_bug_memory(site);
  VET_BLOCKS(1);
  return memory;
}

static void vet_free(void *memory) {
  free(memory);
  VET_BLOCKS(-1);
}

// The next `cap` when `need` elements must fit: 4 or what is needed, then the double, so
// that a loop which adds one element each time copies each element about once.
static int64_t vet_next_cap(int64_t cap, int64_t need) {
  int64_t next = cap > INT64_MAX / 2 ? INT64_MAX : cap * 2;
  if (next < 4) next = 4;
  return next < need ? need : next;
}

// Memory for `next` elements of `size` bytes that begins with the `len` elements of `a`.
// With `cap` 0 the old bytes are a literal or `vet_empty`, so they are copied and never
// go to `realloc`.
static void *vet_grow(void *a, int64_t len, int64_t cap, int64_t next, size_t size, const vet_site *site) {
  size_t bytes;
  if (__builtin_mul_overflow((size_t)next, size, &bytes)) bytes = SIZE_MAX;
  if (cap == 0) {
    void *memory = vet_alloc(bytes, site);
    memcpy(memory, a, (size_t)len * size);
    return memory;
  }
  void *memory = vet_is_refused(bytes) ? NULL : realloc(a, bytes);
  if (VET_RARE(memory == NULL)) vet_bug_memory(site);
  return memory;
}

// ---------------------------------------------------------------- text

// A Text with its owner. `cap` 0 means that nothing must be freed: the bytes are a
// literal in the program file, or the text is empty.
//
// The order of the fields is for speed, and the lists have it too. A `push` writes `len`, and the
// next one reads it at once. Clang likes to read two neighbours with one instruction, and then an
// Apple M4 waits until the write of `len` is complete. The test for growth reads `len` and
// `cap`, so these two are not neighbours. `a` is read only after the test. This is true only
// together with `vet_grow_text`: with growth inside the caller, all three are read at once, and
// this order was slower than the old one. `bench/kernels/README.md` has the numbers.
typedef struct {
  int64_t cap;
  uint8_t *a;
  int64_t len;
} vet_text;

VET_INLINE vet_str vet_look(vet_text t) {
  return (vet_str){t.a, (size_t)t.len};
}

// Nothing writes to a text with `cap` 0, so the cast is safe.
VET_INLINE vet_text vet_literal(const uint8_t *text, int64_t len) {
  return (vet_text){.cap = 0, .a = (uint8_t *)text, .len = len};
}

static vet_text vet_copy_text(vet_str s, const vet_site *site) {
  if (s.size == 0) return (vet_text){.cap = 0, .a = vet_empty, .len = 0};
  uint8_t *a = vet_alloc(s.size, site);
  memcpy(a, s.text, s.size);
  return (vet_text){.cap = (int64_t)s.size, .a = a, .len = (int64_t)s.size};
}

VET_INLINE void vet_free_text(vet_text t) {
  if (t.cap != 0) vet_free(t.a);
}

// `t` with room for `need` bytes. Never inlined: the calls inside would make each function with an
// `append` or a `push` save more registers, also when nothing grows. By value, because a pointer
// would keep a text of one function in memory during a whole loop: such a loop took 60% longer.
static VET_APART vet_text vet_grow_text(vet_text t, int64_t need, const vet_site *site) {
  int64_t next = vet_next_cap(t.cap, need);
  t.a = vet_grow(t.a, t.len, t.cap, next, 1, site);
  t.cap = next;
  return t;
}

// `append`. The checker makes sure that `more` is no part of `t`. An empty `more` gets no
// memory, because `t` can be a literal.
static void vet_append(vet_text *restrict t, vet_str more, const vet_site *site) {
  if (more.size == 0) return;
  int64_t need;
  if (__builtin_add_overflow(t->len, (int64_t)more.size, &need)) need = INT64_MAX;
  if (VET_RARE(need > t->cap)) *t = vet_grow_text(*t, need, site);
  memcpy(t->a + t->len, more.text, more.size);
  t->len = need;
}

// `push`: the UTF-8 form of the character `c`. The numbers from 0xD800 to 0xDFFF are none.
static void vet_push(vet_text *restrict t, int64_t c, const vet_site *site, const vet_site *memory) {
  if (VET_RARE(c < 0 || c > 0x10FFFF || (c >= 0xD800 && c <= 0xDFFF))) vet_bug_index(site, c);
  uint8_t text[4];
  size_t size;
  if (c < 0x80) {
    text[0] = (uint8_t)c;
    size = 1;
  } else if (c < 0x800) {
    text[0] = (uint8_t)(0xC0 | c >> 6);
    text[1] = (uint8_t)(0x80 | (c & 0x3F));
    size = 2;
  } else if (c < 0x10000) {
    text[0] = (uint8_t)(0xE0 | c >> 12);
    text[1] = (uint8_t)(0x80 | (c >> 6 & 0x3F));
    text[2] = (uint8_t)(0x80 | (c & 0x3F));
    size = 3;
  } else {
    text[0] = (uint8_t)(0xF0 | c >> 18);
    text[1] = (uint8_t)(0x80 | (c >> 12 & 0x3F));
    text[2] = (uint8_t)(0x80 | (c >> 6 & 0x3F));
    text[3] = (uint8_t)(0x80 | (c & 0x3F));
    size = 4;
  }
  vet_append(t, (vet_str){text, size}, memory);
}

static vet_text vet_int_to_text(int64_t n, const vet_site *site) {
  char text[VET_INT_TEXT];
  return vet_copy_text(vet_int_text(n, text), site);
}

static vet_text vet_float_to_text(double f, const vet_site *site) {
  char text[VET_FLOAT_TEXT];
  return vet_copy_text(vet_float_text(f, text), site);
}

VET_INLINE vet_text vet_bool_to_text(bool b) {
  return b ? vet_literal("true", 4) : vet_literal("false", 5);
}

VET_INLINE bool vet_eq_text(vet_str a, vet_str b) {
  return a.size == b.size && memcmp(a.text, b.text, a.size) == 0;
}

// Byte by byte, and the shorter text first after an equal beginning. This is also the order
// of the character numbers, because of the form of UTF-8.
VET_INLINE bool vet_less_text(vet_str a, vet_str b) {
  int order = memcmp(a.text, b.text, a.size < b.size ? a.size : b.size);
  return order < 0 || (order == 0 && a.size < b.size);
}

VET_INLINE int64_t vet_len_text(vet_str s) {
  return vet_len((int64_t)s.size);
}

// ---------------------------------------------------------------- map

// What all types of maps share. `src/emit_map.rs` writes the functions that know the types of the
// keys and the values.
//
// The struct of a map has `cap`, `a`, `first`, `used`, `len` and `mask`. `a` points to the entries
// in the order in which their keys were added. `used` counts them with the ones that were removed
// (the holes), and `len` without them. All entries before `first` are holes. All memory of a map is
// one block:
//
//   bits of the holes | slots | entries
//
// so the slots and the bits are found from `a`, in front of it. A slot is 0 or has the hash of a key
// in its upper half and the number of the entry + 1 in its lower half. The slot of a key is the
// first free one from the place that its hash names. So a search ends at the first 0. The number
// of slots is `mask + 1`, a power of two, and at most three quarters of them are in use.
//
// A map without memory has `cap` 0, and `a` points behind one slot that is always 0, so a search
// needs no special case.
static const uint64_t vet_no_keys[2] = {0, 0};

// Random for each run of the program. Without it, somebody who knows this file could send a
// program many keys with the same hash, and each search would look at all of them. No output
// depends on it, because only the order of the entries can be seen.
static uint64_t vet_seed[2];

static void vet_start_maps(void) {
  // Without random numbers from the system, the program still works.
  if (getentropy(vet_seed, sizeof vet_seed) != 0) vet_seed[0] = (uint64_t)time(NULL);
  // Not even, or the product would lose bits.
  vet_seed[1] |= 1;
}

VET_INLINE uint64_t *vet_slots(const void *a, uint64_t mask) {
  return (uint64_t *)a - mask - 1;
}

VET_INLINE bool vet_is_hole(const void *a, uint64_t mask, int64_t entry) {
  return vet_slots(a, mask)[-1 - entry / 64] >> (entry % 64) & 1;
}

static size_t vet_hole_words(uint64_t mask) {
  return (size_t)(mask / 64 + 1);
}

// The start of the block, for `vet_free`.
static void *vet_map_block(void *a, uint64_t mask) {
  return vet_slots(a, mask) - vet_hole_words(mask);
}

VET_INLINE int64_t vet_map_cap(uint64_t mask) {
  return (int64_t)((mask + 1) / 4 * 3);
}

// The smallest `mask` for `len` entries.
static uint64_t vet_map_mask(int64_t len) {
  uint64_t mask = 7;
  while (vet_map_cap(mask) < len) mask = mask * 2 + 1;
  return mask;
}

// Memory for a map with entries of `size` bytes. Returns the place of the entries.
// shortcut: a slot has 32 bits for the number of the entry, so a map has at most 3,221,225,472
// entries, which need more than 40 GB. A program that wants more stops with R008.
static void *vet_alloc_map(uint64_t mask, size_t size, const vet_site *site) {
  size_t words = vet_hole_words(mask) + (size_t)mask + 1;
  bool is_possible = mask <= UINT32_MAX;
  uint64_t *block = vet_alloc(is_possible ? words * sizeof(uint64_t) + (size_t)vet_map_cap(mask) * size : SIZE_MAX, site);
  memset(block, 0, words * sizeof(uint64_t));
  return block + words;
}

// Gives a new entry its slot.
VET_INLINE void vet_put_key(void *a, uint64_t mask, uint32_t hash, int64_t entry) {
  uint64_t *slots = vet_slots(a, mask);
  uint64_t at = hash & mask;
  while (slots[at] != 0) at = (at + 1) & mask;
  slots[at] = (uint64_t)hash << 32 | (uint64_t)(entry + 1);
}

// The entry `from` is now the entry `to`. Only its slot is touched, because the map can have many
// more slots than entries.
static void vet_move_key(void *a, uint64_t mask, uint32_t hash, int64_t from, int64_t to) {
  uint64_t *slots = vet_slots(a, mask);
  uint64_t at = hash & mask;
  while ((slots[at] & UINT32_MAX) != (uint64_t)(from + 1)) at = (at + 1) & mask;
  slots[at] = (uint64_t)hash << 32 | (uint64_t)(to + 1);
}

// None of the first `used` entries is a hole any more.
static void vet_clear_holes(void *a, uint64_t mask, int64_t used) {
  size_t words = (size_t)(used / 64 + 1);
  memset(vet_slots(a, mask) - words, 0, words * sizeof(uint64_t));
}

// Makes an entry a hole. The slots behind its slot move back, so that no search ends too early.
static void vet_drop_key(void *a, uint64_t mask, uint32_t hash, int64_t entry) {
  uint64_t *slots = vet_slots(a, mask);
  slots[-1 - entry / 64] |= (uint64_t)1 << (entry % 64);
  uint64_t free = hash & mask;
  while ((slots[free] & UINT32_MAX) != (uint64_t)(entry + 1)) free = (free + 1) & mask;
  for (uint64_t at = (free + 1) & mask; slots[at] != 0; at = (at + 1) & mask) {
    uint64_t wanted = slots[at] >> 32 & mask;
    // Its search starts between `free` and `at`, without `free`, so it does not need this place.
    if (((at - wanted) & mask) < ((at - free) & mask)) continue;
    slots[free] = slots[at];
    free = at;
  }
  slots[free] = 0;
}

// One step of a hash: all bits of the product count, folded to 64.
VET_INLINE uint64_t vet_mix(uint64_t a, uint64_t b) {
  __uint128_t product = (__uint128_t)a * b;
  return (uint64_t)product ^ (uint64_t)(product >> 64);
}

VET_INLINE uint64_t vet_hash_start(void) {
  return vet_seed[0];
}

VET_INLINE uint64_t vet_hash_int(uint64_t hash, uint64_t n) {
  return vet_mix(hash ^ n, vet_seed[1]);
}

VET_INLINE uint64_t vet_read_8(const uint8_t *from) {
  uint64_t out;
  memcpy(&out, from, 8);
  return out;
}

VET_INLINE uint64_t vet_read_4(const uint8_t *from) {
  uint32_t out;
  memcpy(&out, from, 4);
  return out;
}

// 16 bytes in each step. The last one can read some bytes a second time.
static uint64_t vet_hash_text(uint64_t hash, vet_str s) {
  const uint8_t *at = s.text;
  size_t left = s.size;
  uint64_t a = 0, b = 0;
  hash ^= (uint64_t)s.size;
  while (left > 16) {
    hash = vet_mix(vet_read_8(at) ^ vet_seed[1], vet_read_8(at + 8) ^ hash);
    at += 16;
    left -= 16;
  }
  if (left >= 8) {
    a = vet_read_8(at);
    b = vet_read_8(at + left - 8);
  } else if (left >= 4) {
    a = vet_read_4(at);
    b = vet_read_4(at + left - 4);
  } else if (left > 0) {
    a = (uint64_t)at[0] << 16 | (uint64_t)at[left / 2] << 8 | at[left - 1];
  }
  return vet_mix(vet_mix(a ^ vet_seed[1], b ^ hash), vet_seed[1] ^ hash);
}

// The fixed parts of the report of `t[from..to]` or `byte_at(t, from)`. Both can stop for
// more than one reason, and all messages have numbers, so the messages are here. `at` is
// the line with the place. `from`, `to` and `len` are the starts of value lines, as in
// `vet_site`, and empty for a line that the report does not have.
typedef struct {
  vet_str at, from, to, len, end;
} vet_text_site;

static __attribute__((cold)) void vet_err_line(vet_str name, int64_t n) {
  if (name.size == 0) return;
  vet_err_str(name);
  vet_err_int(n);
  vet_err("\n", 1);
}

static __attribute__((cold)) void vet_err_outside(vet_str t, const vet_text_site *site) {
  vet_err(" is outside a text of length ", 29);
  vet_err_int((int64_t)t.size);
  vet_err("\n", 1);
  vet_err_str(site->at);
}

VET_STOP void vet_bug_part(vet_str t, int64_t from, int64_t to, const vet_text_site *site) {
  vet_bug_begin((vet_str){"error R003: part ", 17});
  vet_err_int(from);
  vet_err("..", 2);
  vet_err_int(to);
  vet_err_outside(t, site);
  vet_err_line(site->from, from);
  vet_err_line(site->to, to);
  vet_err_line(site->len, (int64_t)t.size);
  vet_bug_end(site->end);
}

VET_STOP void vet_bug_byte(vet_str t, int64_t index, const vet_text_site *site) {
  vet_bug_begin((vet_str){"error R003: index ", 18});
  vet_err_int(index);
  vet_err_outside(t, site);
  vet_err_line(site->from, index);
  vet_err_line(site->len, (int64_t)t.size);
  vet_bug_end(site->end);
}

VET_STOP void vet_bug_cut(int64_t at, vet_str name, const vet_text_site *site) {
  vet_bug_begin((vet_str){"error R007: byte ", 17});
  vet_err_int(at);
  vet_err(" is inside a character, so the text cannot be cut there\n", 56);
  vet_err_str(site->at);
  vet_err_line(name, at);
  vet_bug_end(site->end);
}

// The same reports for lists. `insert` can also put a value behind the last one.
VET_STOP void vet_bug_at(int64_t index, int64_t len, const vet_text_site *site) {
  vet_bug_begin((vet_str){"error R003: index ", 18});
  vet_err_int(index);
  vet_err(" is outside a list of length ", 29);
  vet_err_int(len);
  vet_err("\n", 1);
  vet_err_str(site->at);
  vet_err_line(site->from, index);
  vet_err_line(site->len, len);
  vet_bug_end(site->end);
}

VET_STOP void vet_bug_insert(int64_t index, int64_t len, const vet_text_site *site) {
  vet_bug_begin((vet_str){"error R003: place ", 18});
  vet_err_int(index);
  vet_err(" is outside the places 0 to ", 28);
  vet_err_int(len);
  vet_err(" for `insert`\n", 14);
  vet_err_str(site->at);
  vet_err_line(site->from, index);
  vet_err_line(site->len, len);
  vet_bug_end(site->end);
}

VET_STOP void vet_bug_items(int64_t from, int64_t to, int64_t len, bool is_list, const vet_text_site *site) {
  vet_bug_begin((vet_str){"error R003: part ", 17});
  vet_err_int(from);
  vet_err("..", 2);
  vet_err_int(to);
  if (is_list) vet_err(" is outside a list of length ", 29);
  else vet_err(" is outside an array of length ", 31);
  vet_err_int(len);
  vet_err("\n", 1);
  vet_err_str(site->at);
  vet_err_line(site->from, from);
  vet_err_line(site->to, to);
  vet_err_line(site->len, len);
  vet_bug_end(site->end);
}

// The start of the part `x[from..to]` of a list or an array with `len` elements, after a
// check of both ends.
VET_INLINE int64_t vet_items(int64_t from, int64_t to, int64_t len, bool is_list, const vet_text_site *site) {
  if (VET_RARE(from < 0 || from > to || to > len)) vet_bug_items(from, to, len, is_list, site);
  return from;
}

VET_INLINE int64_t vet_at(int64_t index, int64_t len, const vet_text_site *site) {
  if (VET_RARE((uint64_t)index >= (uint64_t)len)) vet_bug_at(index, len, site);
  return index;
}

// `swap` names the first index that is outside, and shows both.
VET_STOP void vet_bug_swap(int64_t i, int64_t j, int64_t len, bool is_list, const vet_text_site *site) {
  vet_bug_begin((vet_str){"error R003: index ", 18});
  vet_err_int((uint64_t)i >= (uint64_t)len ? i : j);
  if (is_list) vet_err(" is outside a list of length ", 29);
  else vet_err(" is outside an array of length ", 31);
  vet_err_int(len);
  vet_err("\n", 1);
  vet_err_str(site->at);
  vet_err_line(site->from, i);
  vet_err_line(site->to, j);
  vet_err_line(site->len, len);
  vet_bug_end(site->end);
}

// Two tests and not one with `||`: with one, Clang could not remove any of them in the kernel
// fannkuch-redux, and it was 7% slower.
VET_INLINE void vet_check_swap(int64_t i, int64_t j, int64_t len, bool is_list, const vet_text_site *site) {
  if (VET_RARE((uint64_t)i >= (uint64_t)len)) vet_bug_swap(i, j, len, is_list, site);
  if (VET_RARE((uint64_t)j >= (uint64_t)len)) vet_bug_swap(i, j, len, is_list, site);
}

// The memory of `list [x; n]` for `n` elements of `size` bytes. Both sites are of the literal.
static void *vet_alloc_list(int64_t n, size_t size, const vet_site *site, const vet_site *memory) {
  if (VET_RARE(n < 0)) vet_bug_index(site, n);
  if (n == 0) return vet_empty;
  size_t bytes;
  if (__builtin_mul_overflow((size_t)n, size, &bytes)) bytes = SIZE_MAX;
  return vet_alloc(bytes, memory);
}

// Whether byte `at`, from 0 to the size, is in the middle of a character. Each byte that
// is not the start of a character has the form 10xxxxxx.
VET_INLINE bool vet_is_inside(vet_str t, int64_t at) {
  return (size_t)at < t.size && (t.text[at] & 0xC0) == 0x80;
}

// `t[from..to]`: a look at some bytes of `t`, valid as long as the look `t` is.
VET_INLINE vet_str vet_part(vet_str t, int64_t from, int64_t to, const vet_text_site *site) {
  if (VET_RARE(from < 0 || from > to || to > (int64_t)t.size)) vet_bug_part(t, from, to, site);
  if (VET_RARE(vet_is_inside(t, from))) vet_bug_cut(from, site->from, site);
  if (VET_RARE(vet_is_inside(t, to))) vet_bug_cut(to, site->to, site);
  return (vet_str){t.text + from, (size_t)(to - from)};
}

VET_INLINE int64_t vet_byte_at(vet_str t, int64_t index, const vet_text_site *site) {
  if (VET_RARE((uint64_t)index >= t.size)) vet_bug_byte(t, index, site);
  return t.text[index];
}

// The number of the character that starts at `*at`, which moves behind it. A Text is
// always valid UTF-8, so the first byte tells how many follow.
VET_INLINE int64_t vet_next_char(vet_str t, int64_t *at) {
  const uint8_t *c = t.text + *at;
  if (c[0] < 0x80) {
    *at += 1;
    return c[0];
  }
  if (c[0] < 0xE0) {
    *at += 2;
    return (c[0] & 0x1F) << 6 | (c[1] & 0x3F);
  }
  if (c[0] < 0xF0) {
    *at += 3;
    return (c[0] & 0x0F) << 12 | (c[1] & 0x3F) << 6 | (c[2] & 0x3F);
  }
  *at += 4;
  return (c[0] & 0x07) << 18 | (c[1] & 0x3F) << 12 | (c[2] & 0x3F) << 6 | (c[3] & 0x3F);
}

static void vet_print_str(vet_str s) {
  vet_print_text(s.text, s.size);
  vet_print_text("\n", 1);
}

// The first and the last of the characters that a report shows as numbers. The same as
// `HIDDEN` in `src/report.rs`.
static const uint32_t vet_hidden[][2] = {
    {0, 0x1F}, {0x7F, 0xA0}, {0xAD, 0xAD}, {0x34F, 0x34F}, {0x61C, 0x61C}, {0x115F, 0x1160}, {0x1680, 0x1680},
    {0x17B4, 0x17B5}, {0x180B, 0x180F}, {0x2000, 0x200F}, {0x2028, 0x202F}, {0x205F, 0x206F}, {0x2800, 0x2800},
    {0x3000, 0x3000}, {0x3164, 0x3164}, {0xFE00, 0xFE0F}, {0xFEFF, 0xFEFF}, {0xFFA0, 0xFFA0}, {0xFFF0, 0xFFFB},
    {0x1BCA0, 0x1BCA3}, {0x1D173, 0x1D17A}, {0xE0000, 0xE0FFF},
};

static __attribute__((cold)) bool vet_is_hidden(int64_t c) {
  for (size_t i = 0; i < sizeof vet_hidden / sizeof *vet_hidden; i++) {
    if (c >= vet_hidden[i][0] && c <= vet_hidden[i][1]) return true;
  }
  return false;
}

// The same text as `quoted_text` in `src/value.rs`, after `visible` in `src/report.rs`.
static __attribute__((cold)) void vet_err_quoted(vet_str s) {
  size_t end = 0;
  for (int shown = 0; end < s.size; end++) {
    // Each byte that is not the start of a character has the form 10xxxxxx.
    if ((s.text[end] & 0xC0) != 0x80 && shown++ == VET_SHOWN_CHARACTERS) break;
  }
  vet_err("\"", 1);
  for (int64_t i = 0; i < (int64_t)end;) {
    int64_t start = i;
    int64_t c = vet_next_char(s, &i);
    switch (c) {
      case '\n': vet_err("\\n", 2); break;
      case '\t': vet_err("\\t", 2); break;
      case '\r': vet_err("\\r", 2); break;
      case '\\': vet_err("\\\\", 2); break;
      case '"': vet_err("\\\"", 2); break;
      default:
        if (!vet_is_hidden(c)) {
          vet_err(s.text + start, (size_t)(i - start));
          break;
        }
        vet_err("\\u{", 3);
        int shift = 0;
        while (c >> shift >= 16) shift += 4;
        for (; shift >= 0; shift -= 4) vet_err(&"0123456789abcdef"[c >> shift & 15], 1);
        vet_err("}", 1);
    }
  }
  vet_err("\"", 1);
  if (end < s.size) {
    vet_err(" ... ", 5);
    vet_err_int((int64_t)(s.size - end));
    vet_err(" more bytes", 11);
  }
}

// ---------------------------------------------------------------- arguments, input, exit code

static int64_t vet_arg_count;
static char **vet_arg_texts;

// Without the name of the program. A caller can leave out even that.
static void vet_keep_args(int count, char **all) {
  vet_arg_count = count > 1 ? count - 1 : 0;
  vet_arg_texts = all + 1;
}

// The place of the first byte that no valid UTF-8 text has there, or the size if all is
// valid. The rules are those of `from_utf8` in Rust, which the interpreter uses: no form
// that is longer than needed, no surrogate and nothing above 0x10FFFF.
static size_t vet_find_not_utf8(const uint8_t *t, size_t size) {
  size_t at = 0;
  while (at < size) {
    // Most input is plain ASCII, and Clang turns this loop into a few vector operations.
    size_t block = size - at < 64 ? size - at : 64;
    uint8_t all = 0;
    for (size_t i = 0; i < block; i++) all |= t[at + i];
    size_t end = at + block;
    if (all < 0x80) {
      at = end;
      continue;
    }
    while (at < end) {
      uint8_t c = t[at];
      if (c < 0x80) {
        at++;
        continue;
      }
      // Only the second byte has other limits than 80 to BF, and only after some first bytes.
      size_t more = c < 0xE0 ? 1 : c < 0xF0 ? 2 : 3;
      uint8_t low = c == 0xE0 ? 0xA0 : c == 0xF0 ? 0x90 : 0x80;
      uint8_t high = c == 0xED ? 0x9F : c == 0xF4 ? 0x8F : 0xBF;
      if (c < 0xC2 || c > 0xF4 || more >= size - at || t[at + 1] < low || t[at + 1] > high) return at;
      for (size_t i = 2; i <= more; i++) {
        if ((t[at + i] & 0xC0) != 0x80) return at;
      }
      at += more + 1;
    }
  }
  return size;
}

// The message comes between the `head` and the `tail` of the site. `arg` is the number of the
// argument, or -1 for the input.
VET_STOP void vet_bug_utf8(int64_t arg, size_t byte, const vet_site *site) {
  vet_bug_begin(site->head);
  if (arg < 0) {
    vet_err("`input`", 7);
  } else {
    vet_err("`args[", 6);
    vet_err_int(arg);
    vet_err("]`", 2);
  }
  vet_err(" is not valid UTF-8: the character at byte ", 43);
  vet_err_int((int64_t)byte);
  vet_err(" is broken", 10);
  vet_err_str(site->tail);
  vet_bug_end(site->end);
}

// The elements of `args`. The system keeps the bytes until the program ends, so each text
// has `cap` 0, as a literal has.
static vet_text *vet_make_args(const vet_site *wrong, const vet_site *memory) {
  if (vet_arg_count == 0) return (vet_text *)vet_empty;
  vet_text *args = vet_alloc((size_t)vet_arg_count * sizeof(vet_text), memory);
  for (int64_t i = 0; i < vet_arg_count; i++) {
    const uint8_t *text = (const uint8_t *)vet_arg_texts[i];
    size_t size = strlen(vet_arg_texts[i]), byte = vet_find_not_utf8(text, size);
    if (byte < size) vet_bug_utf8(i, byte, wrong);
    args[i] = vet_literal(text, (int64_t)size);
  }
  return args;
}

static void vet_free_args(vet_text *args) {
  if (vet_arg_count > 0) vet_free(args);
}

// One `read` cannot ask for more on macOS.
#define VET_MOST_READ ((size_t)1 << 30)

// The whole standard input. It goes directly into the memory of the text. A closed one is
// empty, as `/dev/null` is.
static vet_text vet_read_input(const vet_site *wrong, const vet_site *memory) {
  int64_t cap = 1 << 16;
  struct stat file;
  if (fstat(0, &file) == 0 && S_ISREG(file.st_mode)) {
    // Only a guess that saves growth, because a file can change. One byte more, so that
    // the last `read` can find the end without growth.
    off_t rest = file.st_size - lseek(0, 0, SEEK_CUR);
    if (rest >= cap && rest < INT64_MAX) cap = (int64_t)rest + 1;
  }
  vet_text input = {.cap = cap, .a = vet_alloc((size_t)cap, memory), .len = 0};
  for (;;) {
    if (input.len == input.cap) input = vet_grow_text(input, input.cap, memory);
    size_t room = (size_t)(input.cap - input.len);
    ssize_t n = read(0, input.a + input.len, room < VET_MOST_READ ? room : VET_MOST_READ);
    if (n > 0) {
      input.len += n;
    } else if (n == 0 || errno == EBADF) {
      break;
    } else if (errno == EAGAIN) {
      // Another program made the pipe or the terminal non-blocking.
      struct pollfd wait = {0, POLLIN, 0};
      poll(&wait, 1, -1);
    } else if (errno != EINTR) {
      // Such as a folder or a broken disk. The program has not started, so the code is that
      // of a start without a stack.
      const char *why = strerror(errno);
      vet_err("vet: cannot read the input: ", 28);
      vet_err(why, strlen(why));
      vet_err("\n", 1);
      vet_err_flush();
      vet_end(2);
    }
  }
  size_t byte = vet_find_not_utf8(input.a, (size_t)input.len);
  if (byte < (size_t)input.len) vet_bug_utf8(-1, byte, wrong);
  return input;
}

VET_INLINE void vet_check_exit_code(int64_t code, int64_t high, const vet_site *site) {
  if (VET_RARE(code < 0 || code > high)) vet_bug_index(site, code);
}

// ---------------------------------------------------------------- keys and the terminal

// The thread that runs the program.
static pthread_t vet_program;

// Ctrl-C and the other signals that end a program. Another thread can get the signal, for
// example the one that waits for the end. It passes it on, so that the program stops in the
// middle of its picture and writes nothing after `vet_restore`.
static void vet_on_stop(int number) {
  if (!pthread_equal(pthread_self(), vet_program)) {
    pthread_kill(vet_program, number);
    return;
  }
  vet_restore(true);
  // The signal waits until this handler is over and then ends the program in the normal way.
  signal(number, SIG_DFL);
  raise(number);
}

// Single keys without an echo, if the standard input is a terminal. Ctrl-C still works. Ctrl-Z
// would leave the terminal in this mode, so it is only a byte, and so are Ctrl-S and Ctrl-Q.
static __attribute__((cold)) void vet_take_terminal(void) {
  if (tcgetattr(0, &vet_before) != 0) return;
  vet_program = pthread_self();
  vet_is_changed = 1;
  static const int stops[] = {SIGINT, SIGTERM, SIGHUP, SIGQUIT, SIGUSR1, SIGALRM, SIGXCPU, SIGABRT};
  for (size_t i = 0; i < sizeof stops / sizeof *stops; i++) {
    struct sigaction now;
    // `nohup` and some shells turn a signal off, and that stays so.
    if (sigaction(stops[i], NULL, &now) == 0 && now.sa_handler != SIG_IGN) signal(stops[i], vet_on_stop);
  }
  struct termios keys = vet_before;
  keys.c_lflag &= ~(tcflag_t)(ICANON | ECHO | IEXTEN);
  keys.c_iflag &= ~(tcflag_t)IXON;
  keys.c_cc[VSUSP] = _POSIX_VDISABLE;
  keys.c_cc[VMIN] = 1;
  keys.c_cc[VTIME] = 0;
  while (tcsetattr(0, TCSANOW, &keys) != 0 && errno == EINTR) {}
}

static int64_t vet_now(void) {
  struct timespec now;
  clock_gettime(CLOCK_MONOTONIC, &now);
  return (int64_t)now.tv_sec * 1000000000 + now.tv_nsec;
}

// `wait_byte`: the next byte of the standard input, or -1 after `*left` milliseconds or at the
// end. Takes the time that passed from `*left`. After -1, 0 is left if the time is over, and at
// least 1 if the input has ended, so a program can always tell the two apart. What `Keys::wait`
// in `src/keys.rs` does with a list, this does with real time.
static int64_t vet_wait_byte(int64_t *left, const vet_site *site) {
  enum { MS = 1000000 };
  static bool is_ready;
  // Nanoseconds that passed in earlier calls and that no `left` has lost: parts of a
  // millisecond, and what a wait took too long. This call pays them, so a wait can be a little
  // shorter, but all together are right. Without this, the clock of a game would be slow.
  static int64_t rest;
  if (VET_RARE(*left < 0)) vet_bug_index(site, *left);
  // Before the output, so a fast answer to it has no echo.
  if (!is_ready) vet_take_terminal();
  is_ready = true;
  // The player must see the picture before the answer.
  if (vet_out_used > 0) vet_flush();
  int64_t start = vet_now() - rest;
  for (;;) {
    int64_t passed = vet_now() - start, ms = passed / MS;
    // `select` refuses a time of several years. And `poll` refuses `/dev/tty` on macOS.
    int64_t more = ms >= *left ? 0 : *left - ms > 3600000 ? 3600000 : *left - ms;
    int64_t wait = more == 0 ? 0 : (more * MS - passed % MS + 999) / 1000;
    struct timeval time = {.tv_sec = wait / 1000000, .tv_usec = (int)(wait % 1000000)};
    fd_set input;
    FD_ZERO(&input);
    FD_SET(0, &input);
    int ready = select(1, &input, NULL, NULL, &time);
    if (ready < 0 && errno == EINTR) continue;
    uint8_t byte;
    // A closed input is an input that has ended.
    ssize_t n = ready > 0 ? read(0, &byte, 1) : 0;
    if (n < 0 && (errno == EINTR || errno == EAGAIN)) continue;
    passed = vet_now() - start;
    if (ready == 0 && passed / MS < *left) continue;
    int64_t paid = passed / MS < *left ? passed / MS : *left;
    *left -= paid;
    rest = passed - paid * MS;
    // The computer slept or was stopped. Nobody wants many empty waits after that.
    if (rest > 100 * MS) rest = 0;
    if (n == 1) return byte;
    if (ready != 0 && *left == 0) *left = 1;
    return -1;
  }
}

// ---------------------------------------------------------------- start and stack

// The program runs on a thread with a stack of 1 GiB, as the interpreter does: that
// is 100 KB for each of 10,000 nested calls. The system gives memory only for the
// part that is used. The guard below the stack cannot be read or written. It is much
// larger than one page, so a call with several large values cannot jump over it.
#ifdef VET_QUICK
// Without optimization a call needs more. `src/parts.rs` keeps the functions with large values
// near their optimized size. A call without end fills all of it, so it is not larger still.
#define VET_STACK ((size_t)2 << 30)
#else
#define VET_STACK ((size_t)1 << 30)
#endif
#define VET_GUARD ((size_t)1 << 28)

static void (*vet_main)(void);
static char *vet_guard;
static char vet_signal_stack[1 << 18];

static const vet_recursive *vet_recursive_named(const vet_recursive *rows, size_t count, const char *name) {
  for (size_t i = 0; i < count; i++) {
    size_t size = strlen(rows[i].name);
    // Clang adds `.1` or `.specialized.1` to the name of a changed copy.
    if (strncmp(name, rows[i].name, size) == 0 && (name[size] == 0 || name[size] == '.')) return &rows[i];
  }
  return NULL;
}

// `vet_only_recursive` is the recursive function of a program with just one.
#ifdef VET_QUICK
static const vet_recursive *vet_any_recursive(const char *name) {
  const vet_recursive *found = NULL;
  for (size_t file = 0; found == NULL && file < vet_table_count; file++) {
    found = vet_recursive_named(vet_tables[file]->recursives, vet_tables[file]->recursive_count, name);
  }
  return found;
}

static const vet_recursive *vet_only_recursive(void) {
  const vet_recursive *found = NULL;
  for (size_t file = 0; file < vet_table_count; file++) {
    size_t count = vet_tables[file]->recursive_count;
    if (count > 1 || (count == 1 && found != NULL)) return NULL;
    if (count == 1) found = vet_tables[file]->recursives;
  }
  return found;
}
#else
static const vet_recursive *vet_recursives;
static size_t vet_recursive_count;

static const vet_recursive *vet_any_recursive(const char *name) {
  return vet_recursive_named(vet_recursives, vet_recursive_count, name);
}

static const vet_recursive *vet_only_recursive(void) {
  return vet_recursive_count == 1 ? vet_recursives : NULL;
}
#endif

static const vet_recursive *vet_find_recursive(uintptr_t code) {
  Dl_info info;
  if (!dladdr((void *)code, &info) || info.dli_sname == NULL) return NULL;
  return vet_any_recursive(info.dli_sname);
}

// The recursive function that ran when the stack was full. Only macOS keeps the names
// of static functions and a frame pointer in every function. Elsewhere the report
// has a place only if the program has just one recursive function.
static const vet_recursive *vet_running(const ucontext_t *context) {
  const vet_recursive *only = vet_only_recursive();
  if (only != NULL) return only;
#if defined(__APPLE__) && (defined(__arm64__) || defined(__x86_64__))
#if defined(__arm64__)
  uintptr_t code = __darwin_arm_thread_state64_get_pc(context->uc_mcontext->__ss);
  uintptr_t back = __darwin_arm_thread_state64_get_lr(context->uc_mcontext->__ss);
  uintptr_t frame = __darwin_arm_thread_state64_get_fp(context->uc_mcontext->__ss);
#else
  uintptr_t code = context->uc_mcontext->__ss.__rip, back = code;
  uintptr_t frame = context->uc_mcontext->__ss.__rbp;
#endif
  const vet_recursive *found = vet_find_recursive(code);
  if (found == NULL) found = vet_find_recursive(back);
  uintptr_t low = (uintptr_t)vet_guard + VET_GUARD, high = low + VET_STACK - 2 * sizeof(uintptr_t);
  for (int i = 0; found == NULL && i < 1000 && frame >= low && frame <= high && frame % sizeof(uintptr_t) == 0; i++) {
    const uintptr_t *saved = (const uintptr_t *)frame;
    found = vet_find_recursive(saved[1]);
    if (saved[0] <= frame) break;
    frame = saved[0];
  }
  return found;
#else
  return NULL;
#endif
}

static void vet_on_fault(int number, siginfo_t *info, void *context) {
  uintptr_t at = (uintptr_t)info->si_addr, guard = (uintptr_t)vet_guard;
  if (at < guard || at >= guard + VET_GUARD) {
    // Not the stack, so a mistake of the compiler. The instruction runs again after
    // this handler and then ends the program in the normal way.
    vet_restore(true);
    signal(number, SIG_DFL);
    return;
  }
  static const char head[] = "error R006: calls are nested too deeply: the stack is full\n";
  vet_bug_begin((vet_str){head, sizeof head - 1});
  const vet_recursive *running = vet_running(context);
  vet_bug_end(running == NULL ? (vet_str){"", 0} : running->end);
}

static void *vet_thread(void *unused) {
  // Each thread has its own signal stack. The handler cannot run on the full one.
  stack_t stack = {.ss_sp = vet_signal_stack, .ss_size = sizeof vet_signal_stack}, before;
  sigaltstack(&stack, &before);
  struct sigaction action = {.sa_sigaction = vet_on_fault, .sa_flags = SA_SIGINFO | SA_ONSTACK};
  sigemptyset(&action.sa_mask);
  sigaction(SIGSEGV, &action, NULL);
  sigaction(SIGBUS, &action, NULL);
  vet_main();
  vet_flush();
  vet_restore(false);
#ifdef VET_COUNT
  if (vet_blocks != 0) {
    vet_err("vet: ", 5);
    vet_err_int(vet_blocks);
    vet_err(" blocks were not freed\n", 23);
    vet_err_flush();
    vet_end(102);
  }
#endif
  // The address sanitizer frees the signal stack that it finds here.
  sigaltstack(&before, NULL);
  return NULL;
}

static int vet_start(void (*start)(void)) {
  vet_main = start;
  vet_start_maps();
  vet_out_by_line = isatty(1);
  // A closed pipe is then an error of `write`.
  signal(SIGPIPE, SIG_IGN);
  int flags = MAP_PRIVATE | MAP_ANON;
#ifdef MAP_NORESERVE
  flags |= MAP_NORESERVE;
#endif
  void *memory = mmap(NULL, VET_GUARD + VET_STACK, PROT_READ | PROT_WRITE, flags, -1, 0);
  pthread_attr_t attributes;
  pthread_t thread;
  bool ok = memory != MAP_FAILED && mprotect(memory, VET_GUARD, PROT_NONE) == 0 && pthread_attr_init(&attributes) == 0;
  if (ok) {
    vet_guard = memory;
    ok = pthread_attr_setstack(&attributes, vet_guard + VET_GUARD, VET_STACK) == 0 && pthread_create(&thread, &attributes, vet_thread, NULL) == 0;
  }
  if (!ok) {
    vet_write(2, "vet: cannot reserve the stack\n", 30);
    return 2;
  }
  pthread_join(thread, NULL);
  return vet_exit_code;
}

// ---------------------------------------------------------------- the program
