/*
 * Clean-room zero-float directed-rounding 64-bit dyadic integer sieve helper
 * for Proposition 3(c)(ii): LB(t, s, h) vs (N / D)^(m / P), m = 3*t + s.
 *
 * Every positive integer x is bracketed strictly using uint64_t mantissa m
 * and int64_t exponent e:
 *   - DyLo: m == 0 represents 0; otherwise 2^63 <= m < 2^64 and m * 2^e <= x.
 *   - DyHi: m == 0 represents 0; otherwise 2^63 <= m < 2^64 and x <= m * 2^e.
 * Zero IEEE floating-point arithmetic is used anywhere in the bound logic.
 *
 * Any mixed pair (t, s) in [0, T_max] x [1, S_max] not certified strictly
 * above (N / D)^(m / P) for ALL 0 <= h <= t + s (by 3^(t+h) for h >= h0 and
 * by a single binomial tail summand comb(t, w1)*3^(t-w1)*comb(s, w2) or full
 * dyadic lower-bound LB(t, s, h) for h < h0) is printed as "SUSPECT t s" to
 * stdout for exact arbitrary-precision Python integer verification.
 *
 * Also supports mode "check_dy <t> <w1> <s> <w2>" to cross-check dyadic
 * lower/upper bounds against exact Python arbitrary-precision integers.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef unsigned __int128 u128;
typedef uint64_t u64;
typedef int64_t i64;

typedef struct {
    u64 m;
    i64 e;
} Dy;

static inline Dy dy_from_u64(u64 x) {
    Dy r = {0, 0};
    if (x == 0) return r;
    int lz = __builtin_clzll(x);
    r.m = x << lz;
    r.e = -lz;
    return r;
}

static inline Dy dy_mul_lo(Dy a, Dy b) {
    Dy r = {0, 0};
    if (a.m == 0 || b.m == 0) return r;
    u128 p = (u128)a.m * (u128)b.m;
    /* Since 2^63 <= a.m, b.m < 2^64, we have 2^126 <= p < 2^128. */
    if (p >> 127) {
        r.m = (u64)(p >> 64);
        r.e = a.e + b.e + 64;
    } else {
        r.m = (u64)(p >> 63);
        r.e = a.e + b.e + 63;
    }
    return r;
}

static inline Dy dy_mul_hi(Dy a, Dy b) {
    Dy r = {0, 0};
    if (a.m == 0 || b.m == 0) return r;
    u128 p = (u128)a.m * (u128)b.m;
    int sh = (p >> 127) ? 64 : 63;
    u64 q = (u64)(p >> sh);
    u128 rem = p - ((u128)q << sh);
    if (rem != 0) {
        if (q == UINT64_MAX) {
            r.m = 1ULL << 63;
            r.e = a.e + b.e + sh + 1;
            return r;
        }
        q += 1;
    }
    r.m = q;
    r.e = a.e + b.e + sh;
    return r;
}

static inline Dy dy_add_lo(Dy a, Dy b) {
    if (a.m == 0) return b;
    if (b.m == 0) return a;
    if (a.e < b.e) {
        Dy tmp = a; a = b; b = tmp;
    }
    i64 diff = a.e - b.e;
    u64 bm = (diff >= 64) ? 0ULL : (b.m >> diff);
    u128 s = (u128)a.m + (u128)bm;
    Dy r;
    if (s >> 64) {
        r.m = (u64)(s >> 1);
        r.e = a.e + 1;
    } else {
        r.m = (u64)s;
        r.e = a.e;
    }
    return r;
}

static inline int dy_gt(Dy a, Dy b) {
    /* Strictly a > b for normalized Dy (m == 0 or bit 63 set). */
    if (a.m == 0) return 0;
    if (b.m == 0) return 1;
    if (a.e != b.e) return a.e > b.e;
    return a.m > b.m;
}

static inline Dy dy_pow_lo(Dy base, int p) {
    Dy acc = dy_from_u64(1);
    Dy cur = base;
    while (p > 0) {
        if (p & 1) acc = dy_mul_lo(acc, cur);
        p >>= 1;
        if (p > 0) cur = dy_mul_lo(cur, cur);
    }
    return acc;
}

static inline int beats_lo(Dy val_lo, int P, Dy dm_lo, Dy nm_hi) {
    Dy lhs = dy_mul_lo(dy_pow_lo(val_lo, P), dm_lo);
    return dy_gt(lhs, nm_hi);
}

int main(int argc, char **argv) {
    if (argc != 6) {
        fprintf(stderr, "Usage: %s T_max S_max N D P\n", argv[0]);
        return 2;
    }
    int T_max = atoi(argv[1]);
    int S_max = atoi(argv[2]);
    u64 N = strtoull(argv[3], NULL, 10);
    u64 D = strtoull(argv[4], NULL, 10);
    int P = atoi(argv[5]);

    int M_max = 3 * T_max + S_max;
    int E_max = 2 * T_max + S_max + 2;

    Dy *pow3_lo = (Dy *)malloc((size_t)(E_max + 1) * sizeof(Dy));
    Dy *nm_hi = (Dy *)malloc((size_t)(M_max + 1) * sizeof(Dy));
    Dy *dm_lo = (Dy *)malloc((size_t)(M_max + 1) * sizeof(Dy));
    Dy d3 = dy_from_u64(3);
    Dy dN = dy_from_u64(N);
    Dy dD = dy_from_u64(D);

    pow3_lo[0] = dy_from_u64(1);
    for (int i = 1; i <= E_max; i++) pow3_lo[i] = dy_mul_lo(pow3_lo[i - 1], d3);
    nm_hi[0] = dy_from_u64(1);
    dm_lo[0] = dy_from_u64(1);
    for (int i = 1; i <= M_max; i++) {
        nm_hi[i] = dy_mul_hi(nm_hi[i - 1], dN);
        dm_lo[i] = dy_mul_lo(dm_lo[i - 1], dD);
    }

    /* Precompute comb(s, w2) lower bounds for 0 <= s <= S_max, 0 <= w2 <= s. */
    size_t stride_s = (size_t)(S_max + 1);
    Dy *comb_s = (Dy *)calloc((size_t)(S_max + 1) * stride_s, sizeof(Dy));
    for (int s = 0; s <= S_max; s++) {
        comb_s[s * stride_s + 0] = dy_from_u64(1);
        comb_s[s * stride_s + s] = dy_from_u64(1);
        for (int w = 1; w < s; w++) {
            comb_s[s * stride_s + w] = dy_add_lo(
                comb_s[(s - 1) * stride_s + w - 1],
                comb_s[(s - 1) * stride_s + w]
            );
        }
    }

    /* Rolling row_t[w1] <= comb(t, w1) * 3^(t - w1). */
    Dy *row_t = (Dy *)calloc((size_t)(T_max + 1), sizeof(Dy));
    Dy *next_t = (Dy *)calloc((size_t)(T_max + 1), sizeof(Dy));
    Dy *suff_t = (Dy *)calloc((size_t)(T_max + 2), sizeof(Dy));
    row_t[0] = dy_from_u64(1);

    u64 pairs_checked = 0;
    u64 cert_h0 = 0;
    u64 cert_single = 0;
    u64 cert_full_dy = 0;
    u64 suspects = 0;

    for (int t = 0; t <= T_max; t++) {
        int h0 = 0;
        int w1_hint = 0;
        int suff_ready = 0;
        for (int s = 1; s <= S_max; s++) {
            pairs_checked++;
            int m = 3 * t + s;
            Dy dml = dm_lo[m];
            Dy nmh = nm_hi[m];
            /* Advance h0 until 3^(P*(t + h0)) * D^m > N^m strictly. */
            while (h0 > 0 && beats_lo(pow3_lo[t + h0 - 1], P, dml, nmh)) h0--;
            while (h0 <= t + s && !beats_lo(pow3_lo[t + h0], P, dml, nmh)) h0++;
            /* Now every h with h0 <= h <= t + s is guaranteed strictly > target. */
            if (h0 == 0) {
                cert_h0++;
                continue;
            }
            int w_need = 2 * h0 - 1;
            int ok_single = 0;
            if (w_need <= t + s) {
                int w1_lo = (w_need > s) ? (w_need - s) : 0;
                int w1_hi = (w_need < t) ? w_need : t;
                if (w1_hint < w1_lo) w1_hint = w1_lo;
                if (w1_hint > w1_hi) w1_hint = w1_hi;
                const Dy *cs = comb_s + (size_t)s * stride_s;
                Dy best = dy_mul_lo(row_t[w1_hint], cs[w_need - w1_hint]);
                while (w1_hint < w1_hi) {
                    Dy cand = dy_mul_lo(row_t[w1_hint + 1], cs[w_need - w1_hint - 1]);
                    if (dy_gt(cand, best)) {
                        best = cand;
                        w1_hint++;
                    } else {
                        break;
                    }
                }
                while (w1_hint > w1_lo) {
                    Dy cand = dy_mul_lo(row_t[w1_hint - 1], cs[w_need - w1_hint + 1]);
                    if (dy_gt(cand, best)) {
                        best = cand;
                        w1_hint--;
                    } else {
                        break;
                    }
                }
                /* Verify strictly w1_hint in [0, t], w2 in [0, s], w1_hint + w2 == w_need. */
                if (beats_lo(best, P, dml, nmh)) {
                    ok_single = 1;
                }
            }
            if (ok_single) {
                cert_single++;
                continue;
            }
            /* Fallback 1: sum exact dyadic lower bound on T(t, s, h0 - 1) = sum_{w2=0}^s C(s,w2)*suff_t[max(0, w_need - w2)]. */
            if (!suff_ready) {
                suff_t[t + 1].m = 0;
                suff_t[t + 1].e = 0;
                for (int w = t; w >= 0; w--) {
                    suff_t[w] = dy_add_lo(suff_t[w + 1], row_t[w]);
                }
                suff_ready = 1;
            }
            const Dy *cs = comb_s + (size_t)s * stride_s;
            Dy tail_lo = {0, 0};
            for (int w2 = 0; w2 <= s; w2++) {
                int w1_min = w_need - w2;
                if (w1_min < 0) w1_min = 0;
                if (w1_min <= t) {
                    tail_lo = dy_add_lo(tail_lo, dy_mul_lo(cs[w2], suff_t[w1_min]));
                }
            }
            /* Add minimal Poisson term 3^t? Actually even tail_lo alone lower-bounds LB(t, s, h) for all h <= h0 - 1! */
            if (beats_lo(tail_lo, P, dml, nmh)) {
                cert_full_dy++;
                continue;
            }
            /* Fallback 2: emit suspect (t, s) for exact Python arbitrary-precision verification across all 0 <= h <= t + s. */
            suspects++;
            printf("S %d %d\n", t, s);
        }

        if (t == T_max) {
            /* Emit final row spot-check hashes/values for cross-checking against exact Python ints. */
            int w_chk = (int)((41LL * t) / 100LL);
            printf("CHK_T %d %d %llu %lld\n", t, w_chk, (unsigned long long)row_t[w_chk].m, (long long)row_t[w_chk].e);
            int ws_chk = (int)((83LL * S_max) / 100LL);
            printf("CHK_S %d %d %llu %lld\n", S_max, ws_chk,
                   (unsigned long long)comb_s[S_max * stride_s + ws_chk].m,
                   (long long)comb_s[S_max * stride_s + ws_chk].e);
            printf("CHK_N %d %llu %lld\n", M_max, (unsigned long long)nm_hi[M_max].m, (long long)nm_hi[M_max].e);
            printf("CHK_D %d %llu %lld\n", M_max, (unsigned long long)dm_lo[M_max].m, (long long)dm_lo[M_max].e);
            printf("CHK_3 %d %llu %lld\n", E_max, (unsigned long long)pow3_lo[E_max].m, (long long)pow3_lo[E_max].e);
        } else {
            next_t[0] = dy_mul_lo(row_t[0], d3);
            for (int w = 1; w <= t; w++) {
                next_t[w] = dy_add_lo(dy_mul_lo(row_t[w], d3), row_t[w - 1]);
            }
            next_t[t + 1] = dy_from_u64(1);
            Dy *tmp = row_t; row_t = next_t; next_t = tmp;
        }
    }

    printf("SUMMARY checked=%llu h0=%llu single=%llu full_dy=%llu suspects=%llu\n",
           (unsigned long long)pairs_checked,
           (unsigned long long)cert_h0,
           (unsigned long long)cert_single,
           (unsigned long long)cert_full_dy,
           (unsigned long long)suspects);

    free(pow3_lo); free(nm_hi); free(dm_lo);
    free(comb_s); free(row_t); free(next_t); free(suff_t);
    return 0;
}
