// Paradise runtime. Everything is static, so clang drops whatever a program doesn't use.
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <signal.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <unistd.h>

// No list may exceed this many elements. The verifier assumes it, and pd_grow enforces it.
#define PD_MAX_LEN ((int64_t)1 << 48)

#define PD_LIST(T, L) struct L { T *d; int64_t n, cap; };
typedef struct L_u8 L_u8;
PD_LIST(uint8_t, L_u8)
typedef struct L_L_u8 L_L_u8;
PD_LIST(L_u8, L_L_u8)

static uint8_t pd_out[4096];
static size_t pd_out_n;

static bool pd_write_all(int fd, const uint8_t *p, size_t n) {
    while (n) {
        ssize_t k = write(fd, p, n);
        if (k < 0 && errno == EINTR) continue;
        if (k <= 0) return false;
        p += k;
        n -= (size_t)k;
    }
    return true;
}

static void pd_flush(void) {
    pd_write_all(1, pd_out, pd_out_n);
    pd_out_n = 0;
}

__attribute__((noreturn, cold, noinline)) static void pd_die(const char *msg) {
    pd_flush();
    pd_write_all(2, (const uint8_t *)msg, strlen(msg));
    _exit(134);
}

static void pd_put(const uint8_t *p, int64_t n) {
    if ((size_t)n > sizeof pd_out - pd_out_n) {
        pd_flush();
        if ((size_t)n > sizeof pd_out) {
            pd_write_all(1, p, (size_t)n);
            return;
        }
    }
    memcpy(pd_out + pd_out_n, p, (size_t)n);
    pd_out_n += (size_t)n;
}

static void pd_put_uint(uint64_t u, bool neg) {
    uint8_t b[21];
    int i = 21;
    do b[--i] = (uint8_t)('0' + u % 10); while (u /= 10);
    if (neg) b[--i] = '-';
    pd_put(b + i, 21 - i);
}
static void pd_put_int(int64_t v) { pd_put_uint(v < 0 ? 0 - (uint64_t)v : (uint64_t)v, v < 0); }
static void pd_put_bool(bool b) { b ? pd_put((const uint8_t *)"True", 4) : pd_put((const uint8_t *)"False", 5); }

static void *pd_alloc(int64_t n, size_t size) {
    size_t bytes;
    if (n > PD_MAX_LEN || __builtin_mul_overflow((size_t)n, size, &bytes)) pd_die("out of memory\n");
    void *p = bytes ? malloc(bytes) : NULL;
    if (bytes && !p) pd_die("out of memory\n");
    return p;
}

__attribute__((noinline)) static void *pd_grow(void *d, int64_t *cap, size_t size) {
    int64_t c = *cap < 4 ? 8 : *cap * 2;
    size_t bytes;
    if (c > PD_MAX_LEN || __builtin_mul_overflow((size_t)c, size, &bytes)) pd_die("out of memory\n");
    d = realloc(d, bytes);
    if (!d) pd_die("out of memory\n");
    *cap = c;
    return d;
}

#define PD_PUSH(L, x) do { \
    __typeof__(L) pd_l = (L); __typeof__(*pd_l->d) pd_x = (x); \
    if (pd_l->n == pd_l->cap) pd_l->d = pd_grow(pd_l->d, &pd_l->cap, sizeof *pd_l->d); \
    pd_l->d[pd_l->n++] = pd_x; } while (0)

// Python's floor division. The divisor is proven non-zero, and the quotient proven to fit.
static inline int64_t pd_fdiv(int64_t a, int64_t b) { int64_t q = a / b; return q - (a % b != 0 && (a < 0) != (b < 0)); }
static inline int64_t pd_fmod(int64_t a, int64_t b) { int64_t r = a % b; return r + (r != 0 && (r < 0) != (b < 0) ? b : 0); }

static bool pd_read_fd(int fd, L_u8 *out) {
    for (;;) {
        if (out->n == out->cap) out->d = pd_grow(out->d, &out->cap, 1);
        ssize_t k = read(fd, out->d + out->n, (size_t)(out->cap - out->n));
        if (k < 0 && errno == EINTR) continue;
        if (k < 0) {
            out->n = 0;
            return false;
        }
        if (k == 0) return true;
        out->n += k;
    }
}
static L_u8 pd_read_input(void) {
    L_u8 r = {0};
    if (!pd_read_fd(0, &r)) pd_die("can't read input\n");
    return r;
}

// Paths and arguments are byte lists, so they need a terminating NUL for the system.
static char *pd_cstr(L_u8 s) {
    char *p = pd_alloc(s.n + 1, 1);
    if (s.n) memcpy(p, s.d, (size_t)s.n);
    p[s.n] = 0;
    return p;
}

static bool pd_read_file(L_u8 path, L_u8 *out) {
    char *p = pd_cstr(path);
    int fd = open(p, O_RDONLY);
    free(p);
    if (fd < 0) return false;
    out->n = 0;
    bool ok = pd_read_fd(fd, out);
    return close(fd) == 0 && ok;
}

static bool pd_write_file(L_u8 path, L_u8 data) {
    char *p = pd_cstr(path);
    int fd = open(p, O_WRONLY | O_CREAT | O_TRUNC, 0644);
    free(p);
    if (fd < 0) return false;
    bool ok = pd_write_all(fd, data.d, (size_t)data.n);
    return close(fd) == 0 && ok;
}

static int pd_name_order(const void *a, const void *b) {
    const L_u8 *x = a, *y = b;
    int64_t n = x->n < y->n ? x->n : y->n;
    int c = n ? memcmp(x->d, y->d, (size_t)n) : 0;
    return c ? c : (x->n > y->n) - (x->n < y->n);
}

// The names of what is in a directory, in order, without `.` and `..`. False if it can't be read.
static bool pd_list_dir(L_u8 path, L_L_u8 *out) {
    char *p = pd_cstr(path);
    DIR *dir = opendir(p);
    struct dirent *e;
    free(p);
    if (!dir) return false;
    out->n = 0;
    for (;;) {
        errno = 0;
        e = readdir(dir);
        if (!e) break;
        L_u8 s = {0};
        if (!strcmp(e->d_name, ".") || !strcmp(e->d_name, "..")) continue;
        s.n = s.cap = (int64_t)strlen(e->d_name);
        s.d = pd_alloc(s.n, 1);
        if (s.n) memcpy(s.d, e->d_name, (size_t)s.n);
        PD_PUSH(out, s);
    }
    bool ok = errno == 0;
    if (closedir(dir) || !ok) {
        out->n = 0;
        return false;
    }
    if (out->n) qsort(out->d, (size_t)out->n, sizeof *out->d, pd_name_order);
    return true;
}

// Runs argv[0] from PATH with stdin from /dev/null, and collects its stdout.
// Returns its exit status, which is 127 if there is no such program, or -1 if it was killed.
// The program may use `seconds` of processor time and `megabytes` of memory at most, where 0 means any
// amount. If it is stopped for using more time, the result is -2.
static int64_t pd_run_within(L_L_u8 argv, L_u8 *out, int64_t seconds, int64_t megabytes) {
    int fds[2], st;
    pd_flush();
    if (argv.n == 0 || pipe(fds)) return -1;
    char **av = pd_alloc(argv.n + 1, sizeof *av);
    for (int64_t i = 0; i < argv.n; i++) av[i] = pd_cstr(argv.d[i]);
    av[argv.n] = NULL;
    pid_t pid = fork();
    if (pid == 0) {
        int nul = open("/dev/null", O_RDONLY);
        if (nul < 0 || dup2(nul, 0) < 0 || dup2(fds[1], 1) < 0) _exit(126);
        if (nul > 1) close(nul);
        if (fds[0] > 1) close(fds[0]);
        if (fds[1] > 1) close(fds[1]);
        if (seconds > 0) {
            struct rlimit r = {(rlim_t)seconds, (rlim_t)seconds + 1};
            if (setrlimit(RLIMIT_CPU, &r)) _exit(126);
        }
        if (megabytes > 0) {
            rlim_t bytes = (rlim_t)megabytes << 20;
            if ((bytes >> 20) != (uint64_t)megabytes) _exit(126);
            struct rlimit r = {bytes, bytes};
            if (setrlimit(RLIMIT_AS, &r)) _exit(126);
        }
        execvp(av[0], av);
        _exit(127);
    }
    close(fds[1]);
    out->n = 0;
    bool ok = pid > 0 && pd_read_fd(fds[0], out);
    close(fds[0]);
    for (int64_t i = 0; i < argv.n; i++) free(av[i]);
    free(av);
    if (pid < 0) return -1;
    while (waitpid(pid, &st, 0) < 0) {
        if (errno != EINTR) return -1;
    }
    if (!ok) return -1;
    if (seconds > 0 && WIFSIGNALED(st) && WTERMSIG(st) == SIGXCPU) return -2;
    if (!WIFEXITED(st)) return -1;
    return WEXITSTATUS(st);
}

static int64_t pd_run(L_L_u8 argv, L_u8 *out) { return pd_run_within(argv, out, 0, 0); }

// The program runs on a large stack of its own, because syntax trees and proofs make for deep recursion.
// Below it is a stretch of memory that can't be touched. Running into that ends the program the way
// running out of memory does, instead of crashing it.
#ifndef PD_STACK
#define PD_STACK ((size_t)1 << 30)
#endif
#define PD_GUARD ((size_t)1 << 20)
static char *pd_guard;
static uint8_t pd_signal_stack[1 << 16];
static int pd_result;
static int pd_run_main(void);

static void pd_fault(int sig, siginfo_t *info, void *context) {
    char *at = (char *)info->si_addr;
    (void)context;
    if (pd_guard && at >= pd_guard && at < pd_guard + PD_GUARD) pd_die("out of stack\n");
    // Anything else is a bug in the compiler: let it crash the usual way.
    signal(sig, SIG_DFL);
}

static void *pd_thread(void *arg) {
    stack_t ss = {0}, before;
    struct sigaction sa;
    (void)arg;
    // The handler needs a stack of its own, since it runs when this one is used up.
    ss.ss_sp = pd_signal_stack;
    ss.ss_size = sizeof pd_signal_stack;
    sigaltstack(&ss, &before);
    memset(&sa, 0, sizeof sa);
    sa.sa_sigaction = pd_fault;
    sa.sa_flags = SA_SIGINFO | SA_ONSTACK;
    sigemptyset(&sa.sa_mask);
    sigaction(SIGSEGV, &sa, NULL);
    sigaction(SIGBUS, &sa, NULL);
    pd_result = pd_run_main();
    sigaltstack(&before, NULL);
    return NULL;
}

static int pd_start(void) {
    // Take the biggest stack the system will give, down to the size of an ordinary one.
    for (size_t size = PD_STACK; size >= ((size_t)8 << 20); size /= 4) {
        char *p = mmap(NULL, PD_GUARD + size, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
        pthread_attr_t attr;
        pthread_t thread;
        if (p == MAP_FAILED) continue;
        if (mprotect(p + PD_GUARD, size, PROT_READ | PROT_WRITE) == 0 && pthread_attr_init(&attr) == 0) {
            pd_guard = p;
            bool started = pthread_attr_setstack(&attr, p + PD_GUARD, size) == 0 &&
                           pthread_create(&thread, &attr, pd_thread, NULL) == 0;
            pthread_attr_destroy(&attr);
            if (started) {
                if (pthread_join(thread, NULL)) pd_die("can't join program thread\n");
                return pd_result;
            }
            pd_guard = NULL;
        }
        munmap(p, PD_GUARD + size);
    }
    return pd_run_main();
}

static int pd_argc;
static char **pd_argv;
static L_L_u8 pd_args(void) {
    L_L_u8 r = {0};
    for (int i = 1; i < pd_argc; i++) {
        L_u8 s = {0};
        s.n = s.cap = (int64_t)strlen(pd_argv[i]);
        s.d = pd_alloc(s.n, 1);
        if (s.n) memcpy(s.d, pd_argv[i], (size_t)s.n);
        PD_PUSH(&r, s);
    }
    return r;
}
