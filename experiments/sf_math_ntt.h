/*
 * sf_math_ntt.h
 * Exact algebraic primitives for R_q = Z_q[X]/(X^512 + 1) (q = 3168257),
 * degree-6 cyclotomic extension R_q^{(e)} = R_q[Y]/(Y^6 + Y^3 + 1),
 * FIPS-202 SHA3-256 / SHAKE256, and Golomb-Rice polynomial encoding.
 */
#ifndef SF_MATH_NTT_H
#define SF_MATH_NTT_H

#include <stdint.h>
#include <stddef.h>
#include <string.h>
#include <stdlib.h>

#define CM_N         512
#define CM_Q         3168257
#define CM_K_PK      6
#define CM_EXT_DEG   6
#define CM_WC        19
#define CM_BETA_W    1
#define CM_BETA_R    2
#define CM_MASK_B    1500000
#define CM_RESP_B    (CM_MASK_B - CM_WC * CM_BETA_W)
#define CM_RESP_R_B  (CM_MASK_B - CM_WC * CM_BETA_R)
#define CM_BD_MASK   131072
#define CM_GAMMA_W   17
#define CM_K_REP     32
#define CM_BD_RESP   (CM_BD_MASK - CM_GAMMA_W)

typedef struct {
    int32_t coeffs[CM_N];
} cm_poly_t;

typedef struct {
    cm_poly_t c[CM_EXT_DEG];
} cm_ext_t;

/* -------------------- FIPS-202 Keccak-f[1600] -------------------- */
static const uint64_t KECCAK_RC[24] = {
    0x0000000000000001ULL, 0x0000000000008082ULL, 0x800000000000808aULL,
    0x8000000080008000ULL, 0x000000000000808bULL, 0x0000000080000001ULL,
    0x8000000080008081ULL, 0x8000000000008009ULL, 0x000000000000008aULL,
    0x0000000000000088ULL, 0x0000000080008009ULL, 0x000000008000000aULL,
    0x000000008000808bULL, 0x800000000000008bULL, 0x8000000000008089ULL,
    0x8000000000008003ULL, 0x8000000000008002ULL, 0x8000000000000080ULL,
    0x000000000000800aULL, 0x800000008000000aULL, 0x8000000080008081ULL,
    0x8000000000008080ULL, 0x0000000080000001ULL, 0x8000000080008008ULL
};

static const int KECCAK_ROTC[24] = {
    1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 2, 14,
    27, 41, 56, 8, 25, 43, 62, 18, 39, 61, 20, 44
};

static const int KECCAK_PILN[24] = {
    10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4,
    15, 23, 19, 13, 12, 2, 20, 14, 22, 9, 6, 1
};

static inline uint64_t rotl64(uint64_t x, int s) {
    return (x << s) | (x >> (64 - s));
}

static void keccak_f1600(uint64_t st[25]) {
    for (int round = 0; round < 24; ++round) {
        uint64_t bc[5], t;
        for (int i = 0; i < 5; ++i)
            bc[i] = st[i] ^ st[i + 5] ^ st[i + 10] ^ st[i + 15] ^ st[i + 20];
        for (int i = 0; i < 5; ++i) {
            t = bc[(i + 4) % 5] ^ rotl64(bc[(i + 1) % 5], 1);
            for (int j = 0; j < 25; j += 5) st[j + i] ^= t;
        }
        t = st[1];
        for (int i = 0; i < 24; ++i) {
            int j = KECCAK_PILN[i];
            bc[0] = st[j];
            st[j] = rotl64(t, KECCAK_ROTC[i]);
            t = bc[0];
        }
        for (int j = 0; j < 25; j += 5) {
            for (int i = 0; i < 5; ++i) bc[i] = st[j + i];
            for (int i = 0; i < 5; ++i)
                st[j + i] ^= (~bc[(i + 1) % 5]) & bc[(i + 2) % 5];
        }
        st[0] ^= KECCAK_RC[round];
    }
}

typedef struct {
    uint64_t st[25];
    uint8_t buf[136];
    size_t pos;
    int finalized;
} shake256_ctx_t;

static void shake256_init(shake256_ctx_t *ctx) {
    memset(ctx, 0, sizeof(*ctx));
}

static void shake256_absorb(shake256_ctx_t *ctx, const void *data, size_t len) {
    const uint8_t *p = (const uint8_t *)data;
    for (size_t i = 0; i < len; ++i) {
        ((uint8_t *)ctx->st)[ctx->pos++] ^= p[i];
        if (ctx->pos == 136) {
            keccak_f1600(ctx->st);
            ctx->pos = 0;
        }
    }
}

static void shake256_finalize(shake256_ctx_t *ctx, uint8_t pad_byte) {
    ((uint8_t *)ctx->st)[ctx->pos] ^= pad_byte;
    ((uint8_t *)ctx->st)[135] ^= 0x80;
    keccak_f1600(ctx->st);
    ctx->pos = 0;
    ctx->finalized = 1;
}

static void shake256_squeeze(shake256_ctx_t *ctx, void *out, size_t len) {
    if (!ctx->finalized) shake256_finalize(ctx, 0x1F);
    uint8_t *p = (uint8_t *)out;
    for (size_t i = 0; i < len; ++i) {
        if (ctx->pos == 136) {
            keccak_f1600(ctx->st);
            ctx->pos = 0;
        }
        p[i] = ((const uint8_t *)ctx->st)[ctx->pos++];
    }
}

static void sha3_256(uint8_t out[32], const void *data, size_t len) {
    shake256_ctx_t ctx;
    shake256_init(&ctx);
    shake256_absorb(&ctx, data, len);
    shake256_finalize(&ctx, 0x06);
    memcpy(out, ctx.st, 32);
}

/* -------------------- Modular Arithmetic mod q = 3168257 -------------------- */
static inline int32_t fq_norm(int64_t v) {
    int32_t r = (int32_t)(v % CM_Q);
    if (r < 0) r += CM_Q;
    return r;
}

static inline int32_t fq_center(int32_t v) {
    int32_t r = fq_norm(v);
    if (r > CM_Q / 2) r -= CM_Q;
    return r;
}

static inline int32_t fq_add(int32_t a, int32_t b) {
    int32_t s = a + b;
    if (s >= CM_Q) s -= CM_Q;
    return s;
}

static inline int32_t fq_sub(int32_t a, int32_t b) {
    int32_t s = a - b;
    if (s < 0) s += CM_Q;
    return s;
}

static inline int32_t fq_mul(int32_t a, int32_t b) {
    return (int32_t)(((int64_t)a * (int64_t)b) % CM_Q);
}

static int32_t fq_pow(int32_t base, int64_t exp) {
    int32_t res = 1;
    int32_t b = fq_norm(base);
    while (exp > 0) {
        if (exp & 1) res = fq_mul(res, b);
        b = fq_mul(b, b);
        exp >>= 1;
    }
    return res;
}

static int32_t fq_inv(int32_t a) {
    int32_t x = fq_norm(a);
    if (x == 0) return -1;
    return fq_pow(x, CM_Q - 2);
}

/* -------------------- 512-Point Negacyclic NTT over R_q -------------------- */
static int32_t G_PSI_POW[CM_N];
static int32_t G_PSI_INV_POW[CM_N];
static int32_t G_OMEGA_POW[CM_N];
static int32_t G_OMEGA_INV_POW[CM_N];
static int32_t G_N_INV;

static uint32_t bitrev9(uint32_t x) {
    uint32_t r = 0;
    for (int i = 0; i < 9; ++i) {
        r = (r << 1) | (x & 1u);
        x >>= 1;
    }
    return r;
}

static int cm_ntt_init(void) {
    /* Find primitive 1024-th root of unity psi mod 3168257 (q - 1 = 3094 * 1024). */
    int32_t psi = 0;
    for (int32_t g = 2; g < 100; ++g) {
        int32_t cand = fq_pow(g, (CM_Q - 1) / (2 * CM_N));
        if (fq_pow(cand, CM_N) == CM_Q - 1) {
            psi = cand;
            break;
        }
    }
    if (psi == 0) return -1;
    int32_t psi_inv = fq_inv(psi);
    int32_t omega = fq_mul(psi, psi);
    int32_t omega_inv = fq_inv(omega);
    G_PSI_POW[0] = 1;
    G_PSI_INV_POW[0] = 1;
    G_OMEGA_POW[0] = 1;
    G_OMEGA_INV_POW[0] = 1;
    for (int i = 1; i < CM_N; ++i) {
        G_PSI_POW[i] = fq_mul(G_PSI_POW[i - 1], psi);
        G_PSI_INV_POW[i] = fq_mul(G_PSI_INV_POW[i - 1], psi_inv);
        G_OMEGA_POW[i] = fq_mul(G_OMEGA_POW[i - 1], omega);
        G_OMEGA_INV_POW[i] = fq_mul(G_OMEGA_INV_POW[i - 1], omega_inv);
    }
    G_N_INV = fq_inv(CM_N);
    return 0;
}

static void cm_poly_ntt(cm_poly_t *p) {
    int32_t a[CM_N];
    for (uint32_t i = 0; i < CM_N; ++i) {
        a[bitrev9(i)] = fq_mul(fq_norm(p->coeffs[i]), G_PSI_POW[i]);
    }
    for (int len = 2; len <= CM_N; len <<= 1) {
        int half = len >> 1;
        int step = CM_N / len;
        for (int i = 0; i < CM_N; i += len) {
            for (int j = 0; j < half; ++j) {
                int32_t u = a[i + j];
                int32_t v = fq_mul(a[i + j + half], G_OMEGA_POW[j * step]);
                a[i + j] = fq_add(u, v);
                a[i + j + half] = fq_sub(u, v);
            }
        }
    }
    memcpy(p->coeffs, a, sizeof(a));
}

static void cm_poly_invntt(cm_poly_t *p) {
    int32_t a[CM_N];
    for (uint32_t i = 0; i < CM_N; ++i) {
        a[bitrev9(i)] = fq_norm(p->coeffs[i]);
    }
    for (int len = 2; len <= CM_N; len <<= 1) {
        int half = len >> 1;
        int step = CM_N / len;
        for (int i = 0; i < CM_N; i += len) {
            for (int j = 0; j < half; ++j) {
                int32_t u = a[i + j];
                int32_t v = fq_mul(a[i + j + half], G_OMEGA_INV_POW[j * step]);
                a[i + j] = fq_add(u, v);
                a[i + j + half] = fq_sub(u, v);
            }
        }
    }
    for (int i = 0; i < CM_N; ++i) {
        p->coeffs[i] = fq_mul(fq_mul(a[i], G_N_INV), G_PSI_INV_POW[i]);
    }
}

static void cm_poly_add(cm_poly_t *out, const cm_poly_t *a, const cm_poly_t *b) {
    for (int i = 0; i < CM_N; ++i)
        out->coeffs[i] = fq_add(fq_norm(a->coeffs[i]), fq_norm(b->coeffs[i]));
}

static void cm_poly_sub(cm_poly_t *out, const cm_poly_t *a, const cm_poly_t *b) {
    for (int i = 0; i < CM_N; ++i)
        out->coeffs[i] = fq_sub(fq_norm(a->coeffs[i]), fq_norm(b->coeffs[i]));
}

static void cm_poly_mul(cm_poly_t *out, const cm_poly_t *a, const cm_poly_t *b) {
    cm_poly_t la = *a, lb = *b;
    cm_poly_ntt(&la);
    cm_poly_ntt(&lb);
    for (int i = 0; i < CM_N; ++i)
        out->coeffs[i] = fq_mul(la.coeffs[i], lb.coeffs[i]);
    cm_poly_invntt(out);
}

static int cm_poly_inv(cm_poly_t *out, const cm_poly_t *a) {
    cm_poly_t la = *a;
    cm_poly_ntt(&la);
    for (int i = 0; i < CM_N; ++i) {
        int32_t inv = fq_inv(la.coeffs[i]);
        if (inv < 0) return -1;
        out->coeffs[i] = inv;
    }
    cm_poly_invntt(out);
    return 0;
}

static int cm_poly_eq(const cm_poly_t *a, const cm_poly_t *b) {
    for (int i = 0; i < CM_N; ++i) {
        if (fq_norm(a->coeffs[i]) != fq_norm(b->coeffs[i])) return 0;
    }
    return 1;
}

static int32_t cm_poly_inf_norm(const cm_poly_t *a) {
    int32_t m = 0;
    for (int i = 0; i < CM_N; ++i) {
        int32_t c = fq_center(a->coeffs[i]);
        if (c < 0) c = -c;
        if (c > m) m = c;
    }
    return m;
}

/* -------------------- F_{q^6} = F_q[Y]/(Y^6 + Y^3 + 1) & R_q^{(e)} -------------------- */
static void fq6_mul_scalar(int32_t out[CM_EXT_DEG],
                           const int32_t a[CM_EXT_DEG],
                           const int32_t b[CM_EXT_DEG]) {
    int64_t p[2 * CM_EXT_DEG - 1];
    memset(p, 0, sizeof(p));
    for (int i = 0; i < CM_EXT_DEG; ++i)
        for (int j = 0; j < CM_EXT_DEG; ++j)
            p[i + j] = (p[i + j] + (int64_t)a[i] * b[j]) % CM_Q;
    for (int k = 2 * CM_EXT_DEG - 2; k >= CM_EXT_DEG; --k) {
        int64_t v = p[k];
        p[k - 3] = (p[k - 3] - v) % CM_Q;
        p[k - 6] = (p[k - 6] - v) % CM_Q;
    }
    for (int i = 0; i < CM_EXT_DEG; ++i) out[i] = fq_norm(p[i]);
}

static int fq6_inv_scalar(int32_t out[CM_EXT_DEG], const int32_t in[CM_EXT_DEG]) {
    int32_t r0[16] = {0}, r1[16] = {0}, s0[16] = {0}, s1[16] = {0};
    r0[0] = 1; r0[3] = 1; r0[6] = 1;
    int nz = 0;
    for (int i = 0; i < CM_EXT_DEG; ++i) {
        r1[i] = fq_norm(in[i]);
        if (r1[i] != 0) nz = 1;
    }
    if (!nz) return -1;
    s1[0] = 1;
    for (;;) {
        int dr1 = -1;
        for (int i = 15; i >= 0; --i) if (r1[i] != 0) { dr1 = i; break; }
        if (dr1 < 0) break;
        int dr0 = -1;
        for (int i = 15; i >= 0; --i) if (r0[i] != 0) { dr0 = i; break; }
        int32_t qcoef[16] = {0}, rem[16];
        memcpy(rem, r0, sizeof(rem));
        int32_t linv = fq_inv(r1[dr1]);
        if (linv < 0) return -1;
        for (int d = dr0; d >= dr1; --d) {
            if (rem[d] == 0) continue;
            int32_t cf = fq_mul(rem[d], linv);
            int sh = d - dr1;
            qcoef[sh] = cf;
            for (int i = 0; i <= dr1; ++i)
                rem[i + sh] = fq_sub(rem[i + sh], fq_mul(cf, r1[i]));
        }
        int32_t snew[16];
        memcpy(snew, s0, sizeof(snew));
        for (int i = 0; i < 8; ++i) {
            if (qcoef[i] == 0) continue;
            for (int j = 0; j < 8; ++j)
                if (s1[j] != 0 && i + j < 16)
                    snew[i + j] = fq_sub(snew[i + j], fq_mul(qcoef[i], s1[j]));
        }
        memcpy(r0, r1, sizeof(r0));
        memcpy(r1, rem, sizeof(r1));
        memcpy(s0, s1, sizeof(s0));
        memcpy(s1, snew, sizeof(s1));
    }
    for (int i = 1; i < 16; ++i) if (r0[i] != 0) return -1;
    int32_t ginv = fq_inv(r0[0]);
    if (ginv < 0) return -1;
    for (int i = 0; i < CM_EXT_DEG; ++i) out[i] = fq_mul(s0[i], ginv);
    return 0;
}

static void cm_ext_embed(cm_ext_t *out, const cm_poly_t *base) {
    memset(out, 0, sizeof(*out));
    out->c[0] = *base;
}

static inline void cm_ext_add(cm_ext_t *out, const cm_ext_t *a, const cm_ext_t *b) {
    for (int u = 0; u < CM_EXT_DEG; ++u) cm_poly_add(&out->c[u], &a->c[u], &b->c[u]);
}

static inline void cm_ext_sub(cm_ext_t *out, const cm_ext_t *a, const cm_ext_t *b) {
    for (int u = 0; u < CM_EXT_DEG; ++u) cm_poly_sub(&out->c[u], &a->c[u], &b->c[u]);
}

/* Multiply R_q^{(e)} element by diagonal scalar x in F_{q^6} (fast O(e^2 * N) without NTT). */
static void cm_ext_mul_scalar(cm_ext_t *out, const int32_t x[CM_EXT_DEG], const cm_ext_t *b) {
    cm_ext_t res;
    memset(&res, 0, sizeof(res));
    for (int k = 0; k < CM_N; ++k) {
        int32_t bk[CM_EXT_DEG], ok[CM_EXT_DEG];
        for (int u = 0; u < CM_EXT_DEG; ++u) bk[u] = fq_norm(b->c[u].coeffs[k]);
        fq6_mul_scalar(ok, x, bk);
        for (int u = 0; u < CM_EXT_DEG; ++u) res.c[u].coeffs[k] = ok[u];
    }
    *out = res;
}

/* Full R_q^{(e)} * R_q^{(e)} product via per-component NTT + F_{q^6} slot product. */
static void cm_ext_mul(cm_ext_t *out, const cm_ext_t *a, const cm_ext_t *b) {
    cm_ext_t la = *a, lb = *b, res;
    for (int u = 0; u < CM_EXT_DEG; ++u) {
        cm_poly_ntt(&la.c[u]);
        cm_poly_ntt(&lb.c[u]);
    }
    for (int s = 0; s < CM_N; ++s) {
        int32_t as[CM_EXT_DEG], bs[CM_EXT_DEG], os[CM_EXT_DEG];
        for (int u = 0; u < CM_EXT_DEG; ++u) {
            as[u] = la.c[u].coeffs[s];
            bs[u] = lb.c[u].coeffs[s];
        }
        fq6_mul_scalar(os, as, bs);
        for (int u = 0; u < CM_EXT_DEG; ++u) res.c[u].coeffs[s] = os[u];
    }
    for (int u = 0; u < CM_EXT_DEG; ++u) cm_poly_invntt(&res.c[u]);
    *out = res;
}

/* -------------------- XOF Polynomial Samplers -------------------- */
static uint32_t xof_u32(shake256_ctx_t *ctx) {
    uint8_t b[4];
    shake256_squeeze(ctx, b, 4);
    return (uint32_t)b[0] | ((uint32_t)b[1] << 8) | ((uint32_t)b[2] << 16) | ((uint32_t)b[3] << 24);
}

static void cm_sample_uniform(cm_poly_t *out, const char *dom, const uint8_t *seed, size_t slen, uint32_t idx) {
    shake256_ctx_t ctx;
    shake256_init(&ctx);
    shake256_absorb(&ctx, dom, strlen(dom));
    shake256_absorb(&ctx, seed, slen);
    shake256_absorb(&ctx, &idx, sizeof(idx));
    uint32_t lim = UINT32_MAX - (UINT32_MAX % (uint32_t)CM_Q);
    for (int i = 0; i < CM_N; ++i) {
        uint32_t v;
        do { v = xof_u32(&ctx); } while (v >= lim);
        out->coeffs[i] = (int32_t)(v % (uint32_t)CM_Q);
    }
}

static void cm_sample_bounded(cm_poly_t *out, const char *dom, const uint8_t *seed, size_t slen, uint32_t idx, int32_t bound) {
    shake256_ctx_t ctx;
    shake256_init(&ctx);
    shake256_absorb(&ctx, dom, strlen(dom));
    shake256_absorb(&ctx, seed, slen);
    shake256_absorb(&ctx, &idx, sizeof(idx));
    uint32_t range = (uint32_t)(2 * bound + 1);
    uint32_t lim = UINT32_MAX - (UINT32_MAX % range);
    for (int i = 0; i < CM_N; ++i) {
        uint32_t v;
        do { v = xof_u32(&ctx); } while (v >= lim);
        out->coeffs[i] = fq_norm((int32_t)(v % range) - bound);
    }
}

static void cm_sample_ternary(cm_poly_t *out, const char *dom, const uint8_t *seed, size_t slen, int weight) {
    shake256_ctx_t ctx;
    shake256_init(&ctx);
    shake256_absorb(&ctx, dom, strlen(dom));
    shake256_absorb(&ctx, seed, slen);
    memset(out, 0, sizeof(*out));
    int placed = 0;
    while (placed < weight) {
        uint32_t v = xof_u32(&ctx);
        int pos = (int)(v & (CM_N - 1));
        if (out->coeffs[pos] == 0) {
            out->coeffs[pos] = ((v >> 9) & 1u) ? (CM_Q - 1) : 1;
            placed++;
        }
    }
}

static inline void cm_rel_eval(cm_poly_t *out, const cm_poly_t A[CM_K_PK], const cm_poly_t x[CM_K_PK]) {
    memset(out, 0, sizeof(*out));
    for (int j = 0; j < CM_K_PK; ++j) {
        cm_poly_t prod;
        cm_poly_mul(&prod, &A[j], &x[j]);
        cm_poly_add(out, out, &prod);
    }
}

static void cm_rel_eval_pre_ntt(cm_poly_t *out, const cm_poly_t A_ntt[CM_K_PK], const cm_poly_t x[CM_K_PK]) {
    cm_poly_t acc;
    memset(&acc, 0, sizeof(acc));
    for (int j = 0; j < CM_K_PK; ++j) {
        cm_poly_t lx = x[j];
        cm_poly_ntt(&lx);
        for (int i = 0; i < CM_N; ++i)
            acc.coeffs[i] = fq_add(acc.coeffs[i], fq_mul(A_ntt[j].coeffs[i], lx.coeffs[i]));
    }
    cm_poly_invntt(&acc);
    *out = acc;
}

static inline void cm_rel2_eval_pre_ntt(cm_poly_t *out, const cm_poly_t A_ntt[2], const cm_poly_t x[2]) {
    cm_poly_t acc;
    memset(&acc, 0, sizeof(acc));
    for (int j = 0; j < 2; ++j) {
        cm_poly_t lx = x[j];
        cm_poly_ntt(&lx);
        for (int i = 0; i < CM_N; ++i)
            acc.coeffs[i] = fq_add(acc.coeffs[i], fq_mul(A_ntt[j].coeffs[i], lx.coeffs[i]));
    }
    cm_poly_invntt(&acc);
    *out = acc;
}

/* -------------------- Golomb-Rice Codec (Matching lotrs_codec.c) -------------------- */
typedef struct {
    uint8_t *buf;
    size_t cap, byte_pos;
    uint8_t bit_pos;
} rice_writer_t;

typedef struct {
    const uint8_t *buf;
    size_t cap, byte_pos;
    uint8_t bit_pos;
} rice_reader_t;

static void rw_write_bits(rice_writer_t *w, uint64_t val, uint8_t nbits) {
    for (uint8_t i = 0; i < nbits; ++i) {
        if (w->byte_pos >= w->cap) return;
        uint8_t bit = (uint8_t)((val >> i) & 1u);
        w->buf[w->byte_pos] |= (uint8_t)(bit << w->bit_pos);
        if (++w->bit_pos >= 8u) { w->bit_pos = 0; w->byte_pos++; }
    }
}

static int rr_read_bits(rice_reader_t *r, uint8_t nbits, uint64_t *out) {
    *out = 0;
    for (uint8_t i = 0; i < nbits; ++i) {
        if (r->byte_pos >= r->cap) return -1;
        uint8_t bit = (uint8_t)((r->buf[r->byte_pos] >> r->bit_pos) & 1u);
        *out |= ((uint64_t)bit << i);
        if (++r->bit_pos >= 8u) { r->bit_pos = 0; r->byte_pos++; }
    }
    return 0;
}

static int cm_rice_pack(uint8_t *out, size_t cap, const int32_t *coeffs, uint32_t d,
                        uint32_t rice_k, int64_t bound, size_t *written) {
    rice_writer_t w = { out, cap, 0, 0 };
    memset(out, 0, cap);
    uint64_t low_mask = (rice_k == 0) ? 0ULL : ((1ULL << rice_k) - 1ULL);
    for (uint32_t i = 0; i < d; ++i) {
        int64_t c = fq_center(coeffs[i]);
        uint64_t abs_c = (uint64_t)(c < 0 ? -c : c);
        if ((int64_t)abs_c > bound) return -1;
        uint64_t low = abs_c & low_mask;
        uint64_t high = abs_c >> rice_k;
        rw_write_bits(&w, low, (uint8_t)rice_k);
        for (uint64_t u = 0; u < high; ++u) rw_write_bits(&w, 1u, 1);
        rw_write_bits(&w, 0u, 1);
        if (abs_c != 0) rw_write_bits(&w, (c < 0) ? 1u : 0u, 1);
    }
    if (w.bit_pos > 0) { w.bit_pos = 0; w.byte_pos++; }
    *written = w.byte_pos;
    return 0;
}

static int cm_rice_unpack(int32_t *coeffs, uint32_t d, const uint8_t *in, size_t len,
                          uint32_t rice_k, int64_t bound) {
    rice_reader_t r = { in, len, 0, 0 };
    uint64_t max_high = (uint64_t)(bound >> rice_k) + 1ULL;
    for (uint32_t i = 0; i < d; ++i) {
        uint64_t low = 0, high = 0;
        if (rr_read_bits(&r, (uint8_t)rice_k, &low) != 0) return -1;
        while (high < max_high) {
            uint64_t bit = 0;
            if (rr_read_bits(&r, 1, &bit) != 0) return -1;
            if (bit == 0) break;
            high++;
        }
        uint64_t abs_c = (high << rice_k) | low;
        if ((int64_t)abs_c > bound) return -1;
        if (abs_c == 0) {
            coeffs[i] = 0;
        } else {
            uint64_t sign = 0;
            if (rr_read_bits(&r, 1, &sign) != 0) return -1;
            int64_t sc = sign ? -(int64_t)abs_c : (int64_t)abs_c;
            coeffs[i] = fq_norm(sc);
        }
    }
    return 0;
}

/* -------------------- F_q Modular Gaussian Elimination (m x m) -------------------- */
static int fq_solve_linear_system(int m, int32_t *mat, int32_t *rhs, int32_t *sol) {
    for (int col = 0; col < m; ++col) {
        int piv = -1;
        for (int row = col; row < m; ++row) {
            if (mat[row * m + col] != 0) { piv = row; break; }
        }
        if (piv < 0) return -1;
        if (piv != col) {
            for (int j = col; j < m; ++j) {
                int32_t tmp = mat[col * m + j];
                mat[col * m + j] = mat[piv * m + j];
                mat[piv * m + j] = tmp;
            }
            int32_t tr = rhs[col]; rhs[col] = rhs[piv]; rhs[piv] = tr;
        }
        int32_t pinv = fq_inv(mat[col * m + col]);
        for (int j = col; j < m; ++j) mat[col * m + j] = fq_mul(mat[col * m + j], pinv);
        rhs[col] = fq_mul(rhs[col], pinv);
        for (int row = 0; row < m; ++row) {
            if (row == col) continue;
            int32_t f = mat[row * m + col];
            if (f == 0) continue;
            for (int j = col; j < m; ++j)
                mat[row * m + j] = fq_sub(mat[row * m + j], fq_mul(f, mat[col * m + j]));
            rhs[row] = fq_sub(rhs[row], fq_mul(f, rhs[col]));
        }
    }
    for (int i = 0; i < m; ++i) sol[i] = rhs[i];
    return 0;
}

#endif /* SF_MATH_NTT_H */
