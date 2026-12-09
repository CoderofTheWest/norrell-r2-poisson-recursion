#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <pthread.h>

typedef unsigned __int128 u128;
typedef uint64_t u64;

static inline u64 mulmod(u64 a, u64 b, u64 p) {
    return (u64)(((u128)a * (u128)b) % p);
}

static u64 powmod(u64 a, u64 e, u64 p) {
    u64 r = 1 % p;
    a %= p;
    while (e) {
        if (e & 1) r = mulmod(r, a, p);
        a = mulmod(a, a, p);
        e >>= 1;
    }
    return r;
}

typedef struct {
    int s, nI, nSh, L, r;
    int I_a[8], I_b[8], Sh[8];
    u64 num, den;
    int use_frob7;
    int n_states;
    int *digits;     // n_states * s
    int n_orbs;
    int *orb_rep;
    int *orb_per;
    int *orb_elems;  // n_orbs * s
    int n_primes;
    u64 *primes;
    u64 *w3s;
    u64 *zss;
    u64 *out_res;
    int next_idx;
    pthread_mutex_t mu;
} Job;

static void init_orbits(Job *J) {
    int s = J->s, N = 1;
    for (int i = 0; i < s; i++) N *= 3;
    J->n_states = N;
    J->digits = malloc((size_t)N * s * sizeof(int));
    for (int u = 0; u < N; u++) {
        int x = u;
        for (int i = 0; i < s; i++) { J->digits[u*s + i] = x % 3; x /= 3; }
    }
    int *rot = malloc((size_t)N * sizeof(int));
    for (int u = 0; u < N; u++) {
        int v = 0, pw = 1;
        for (int i = 0; i < s; i++) {
            v += J->digits[u*s + ((i + 1) % s)] * pw;
            pw *= 3;
        }
        rot[u] = v;
    }
    int *seen = calloc((size_t)N, sizeof(int));
    J->orb_rep = malloc((size_t)N * sizeof(int));
    J->orb_per = malloc((size_t)N * sizeof(int));
    J->orb_elems = malloc((size_t)N * s * sizeof(int));
    int no = 0;
    for (int u = 0; u < N; u++) {
        if (seen[u]) continue;
        int cur = u, per = 0;
        while (!seen[cur]) {
            seen[cur] = 1;
            J->orb_elems[no*s + per] = cur;
            cur = rot[cur];
            per++;
        }
        J->orb_rep[no] = u;
        J->orb_per[no] = per;
        no++;
    }
    J->n_orbs = no;
    free(rot);
    free(seen);
}

static void matmul_mod(int d, const u64 *A, const u64 *B, u64 *C, u64 p) {
    // Requires d * (p-1)^2 < 2^128; we pick p < 2^58 and d <= 315 so d*p^2 < 2^125
    u64 *BT = malloc((size_t)d * d * sizeof(u64));
    for (int i = 0; i < d; i++)
        for (int j = 0; j < d; j++)
            BT[(size_t)j*d + i] = B[(size_t)i*d + j];
    for (int i = 0; i < d; i++) {
        const u64 *ai = A + (size_t)i*d;
        u64 *ci = C + (size_t)i*d;
        for (int j = 0; j < d; j++) {
            const u64 *bj = BT + (size_t)j*d;
            u128 acc = 0;
            for (int k = 0; k < d; k++) {
                acc += (u128)ai[k] * (u128)bj[k];
            }
            ci[j] = (u64)(acc % p);
        }
    }
    free(BT);
}

static u64 trace_pow_mod(int d, const u64 *M, int r, u64 p) {
    size_t sz = (size_t)d * d;
    u64 *base = malloc(sz * sizeof(u64));
    u64 *res = calloc(sz, sizeof(u64));
    u64 *tmp = malloc(sz * sizeof(u64));
    memcpy(base, M, sz * sizeof(u64));
    int has_res = 0;
    int e = r;
    while (e > 0) {
        if (e & 1) {
            if (!has_res) {
                memcpy(res, base, sz * sizeof(u64));
                has_res = 1;
            } else {
                matmul_mod(d, res, base, tmp, p);
                u64 *sw = res; res = tmp; tmp = sw;
            }
        }
        e >>= 1;
        if (e > 0) {
            matmul_mod(d, base, base, tmp, p);
            u64 *sw = base; base = tmp; tmp = sw;
        }
    }
    u128 tr = 0;
    for (int i = 0; i < d; i++) tr += res[(size_t)i*d + i];
    free(base); free(res); free(tmp);
    return (u64)(tr % p);
}

static u64 compute_prime(const Job *J, u64 p, u64 w3, u64 zs) {
    int s = J->s, N = J->n_states, no = J->n_orbs;
    u64 fac[3];
    u64 w2 = mulmod(w3, w3, p);
    fac[0] = (J->num + J->den) % p;
    fac[1] = (J->num + mulmod(J->den, w3, p)) % p;
    fac[2] = (J->num + mulmod(J->den, w2, p)) % p;

    u64 *diag = malloc((size_t)no * sizeof(u64));
    for (int a = 0; a < no; a++) {
        const int *du = J->digits + J->orb_rep[a] * s;
        u64 val = 1;
        for (int e = 0; e < J->nI; e++) {
            int sum = du[J->I_a[e]] + du[J->I_b[e]];
            if (sum >= 3) sum -= 3;
            val = mulmod(val, fac[sum], p);
        }
        if (J->L > 0) {
            u64 lf = 1;
            for (int i = 0; i < s; i++) lf = mulmod(lf, fac[du[i]], p);
            for (int l = 0; l < J->L; l++) val = mulmod(val, lf, p);
        }
        diag[a] = val;
    }

    // Precompute T[orb_rep[a], v] for all a in 0..no-1, v in 0..N-1
    u64 *Trow = malloc((size_t)no * N * sizeof(u64));
    for (int a = 0; a < no; a++) {
        const int *du = J->digits + J->orb_rep[a] * s;
        u64 da = diag[a];
        u64 *row = Trow + (size_t)a * N;
        for (int v = 0; v < N; v++) {
            const int *dv = J->digits + v * s;
            u64 val = da;
            for (int i = 0; i < s; i++) {
                int ui = du[i];
                for (int q = 0; q < J->nSh; q++) {
                    int j = i + J->Sh[q];
                    if (j >= s) j -= s;
                    int sm = ui + dv[j];
                    if (sm >= 3) sm -= 3;
                    val = mulmod(val, fac[sm], p);
                }
            }
            row[v] = val;
        }
    }

    u64 *zpow = malloc((size_t)s * sizeof(u64));
    u64 zinv = powmod(zs, p - 2, p);
    zpow[0] = 1;
    for (int k = 1; k < s; k++) zpow[k] = mulmod(zpow[k-1], zinv, p);

    int *act = malloc((size_t)no * sizeof(int));
    u64 *M = malloc((size_t)no * no * sizeof(u64));
    u128 total = 0;

    int m_list[8], m_mult[8], nm = 0;
    if (J->use_frob7) {
        m_list[0] = 0; m_mult[0] = 1;
        m_list[1] = 1; m_mult[1] = 3;
        m_list[2] = 3; m_mult[2] = 3;
        nm = 3;
    } else {
        for (int m = 0; m < s; m++) { m_list[m] = m; m_mult[m] = 1; }
        nm = s;
    }

    for (int mi = 0; mi < nm; mi++) {
        int m = m_list[mi];
        int d = 0;
        for (int a = 0; a < no; a++) {
            if ((m * J->orb_per[a]) % s == 0) act[d++] = a;
        }
        for (int ia = 0; ia < d; ia++) {
            int a = act[ia];
            const u64 *row = Trow + (size_t)a * N;
            u64 *mr = M + (size_t)ia * d;
            for (int ib = 0; ib < d; ib++) {
                int b = act[ib];
                int per = J->orb_per[b];
                const int *el = J->orb_elems + b * s;
                u128 acc = 0;
                for (int sh = 0; sh < per; sh++) {
                    acc += (u128)zpow[(m * sh) % s] * (u128)row[el[sh]];
                }
                mr[ib] = (u64)(acc % p);
            }
        }
        u64 tr = trace_pow_mod(d, M, J->r, p);
        total += (u128)m_mult[mi] * (u128)tr;
    }

    free(diag); free(Trow); free(zpow); free(act); free(M);
    return (u64)(total % p);
}

static void *worker(void *arg) {
    Job *J = (Job *)arg;
    while (1) {
        pthread_mutex_lock(&J->mu);
        int idx = J->next_idx++;
        pthread_mutex_unlock(&J->mu);
        if (idx >= J->n_primes) break;
        J->out_res[idx] = compute_prime(J, J->primes[idx], J->w3s[idx], J->zss[idx]);
    }
    return NULL;
}

int main(void) {
    Job J;
    memset(&J, 0, sizeof(J));
    int nthreads = 10;
    if (scanf("%d %d %d %d %d %llu %llu %d %d",
              &J.s, &J.nI, &J.nSh, &J.L, &J.r,
              &J.num, &J.den, &J.use_frob7, &J.n_primes) != 9) return 1;
    for (int i = 0; i < J.nI; i++) scanf("%d %d", &J.I_a[i], &J.I_b[i]);
    for (int i = 0; i < J.nSh; i++) scanf("%d", &J.Sh[i]);
    J.primes = malloc((size_t)J.n_primes * sizeof(u64));
    J.w3s = malloc((size_t)J.n_primes * sizeof(u64));
    J.zss = malloc((size_t)J.n_primes * sizeof(u64));
    J.out_res = malloc((size_t)J.n_primes * sizeof(u64));
    for (int i = 0; i < J.n_primes; i++)
        scanf("%llu %llu %llu", &J.primes[i], &J.w3s[i], &J.zss[i]);

    init_orbits(&J);
    pthread_mutex_init(&J.mu, NULL);
    pthread_t th[16];
    if (J.n_primes < nthreads) nthreads = J.n_primes;
    for (int t = 0; t < nthreads; t++) pthread_create(&th[t], NULL, worker, &J);
    for (int t = 0; t < nthreads; t++) pthread_join(th[t], NULL);
    for (int i = 0; i < J.n_primes; i++) printf("%llu\n", J.out_res[i]);
    return 0;
}
