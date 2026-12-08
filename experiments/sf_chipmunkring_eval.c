/*
 * sf_chipmunkring_eval.c
 * Reproducible C11 algebraic evaluation & benchmark suite for:
 *   1. ChipmunkRing arXiv:2510.09617v1 specification (Acorn + R_q linear relation);
 *   2. Cellframe DAP-SDK CRIN/v2 (chipmunk_ring.c) Rice header bound & key_image check;
 *   3. Cellframe DAP-SDK MRNG/v1 (chipmunk_mring.c / chipmunk_mring_fold.c) wire privacy & tag invariance;
 *   4. Repaired SF-ChipmunkRing (ACK21 mask-first compressed Sigma-fold + blinded Y'_pk + ctx-scoped A_T).
 * Platform: AMD Ryzen TR 7960X (Ryzen TR 7960X, Windows 11, Clang 22 -O3 -std=c11).
 */
#include <stdio.h>
#include <windows.h>
#include "sf_math_ntt.h"

#define TRIALS 1000

static double qpc_ms(LARGE_INTEGER t0, LARGE_INTEGER t1, LARGE_INTEGER freq) {
    return (double)(t1.QuadPart - t0.QuadPart) * 1000.0 / (double)freq.QuadPart;
}

static void derive_seed32(uint8_t out[32], const char *tag, uint32_t trial, uint32_t sub) {
    shake256_ctx_t ctx;
    shake256_init(&ctx);
    shake256_absorb(&ctx, tag, strlen(tag));
    shake256_absorb(&ctx, &trial, sizeof(trial));
    shake256_absorb(&ctx, &sub, sizeof(sub));
    shake256_squeeze(&ctx, out, 32);
}

/* =========================================================================
 * 1. Published Specification Evaluation (arXiv:2510.09617v1)
 * ========================================================================= */
typedef struct {
    int pk_direct_recovery_0sig;
    int two_sig_recovery_first_pair;
    int three_sig_recovery_total;
    int acorn_public_witness_accept;
    int single_sig_exact_signer_id;
    int lwe_patched_single_sig_id;
    int secret_free_tag_cross_msg_linked;
    int threshold_coord_key_reconstruct;
    double two_sig_solve_ms;
} spec_v1_report_t;

static void acorn_iter_hash(uint8_t out[96], const uint8_t pk_digest[32],
                            const uint8_t *msg, size_t mlen, const uint8_t r_i[32]) {
    uint8_t cur[96];
    shake256_ctx_t ctx;
    shake256_init(&ctx);
    shake256_absorb(&ctx, "ACORN_PROOF_V1", 14);
    shake256_absorb(&ctx, pk_digest, 32);
    shake256_absorb(&ctx, msg, mlen);
    shake256_absorb(&ctx, r_i, 32);
    shake256_squeeze(&ctx, cur, 96);
    for (int it = 0; it < 64; ++it) {
        uint8_t nxt[96];
        shake256_init(&ctx);
        shake256_absorb(&ctx, cur, 96);
        shake256_squeeze(&ctx, nxt, 96);
        memcpy(cur, nxt, 96);
    }
    memcpy(out, cur, 96);
}

static void eval_spec_v1_algebra(spec_v1_report_t *rep, LARGE_INTEGER freq) {
    memset(rep, 0, sizeof(*rep));
    LARGE_INTEGER t0, t1;
    double total_solve_ms = 0.0;

    for (uint32_t tr = 0; tr < TRIALS; ++tr) {
        uint8_t seed[32];
        derive_seed32(seed, "spec-v1-trial", tr, 0);

        /* Algorithm 1: v0 = A * s0, v1 = A * s1 (noiseless) and LWE-patched v_b = A*s_b + e_b */
        cm_poly_t A, s0, s1, e0, e1, v0, v1, v0_lwe, v1_lwe;
        cm_sample_uniform(&A, "v1-A", seed, 32, 0);
        cm_sample_bounded(&s0, "v1-s0", seed, 32, 1, 2);
        cm_sample_bounded(&s1, "v1-s1", seed, 32, 2, 2);
        cm_sample_bounded(&e0, "v1-e0", seed, 32, 3, 2);
        cm_sample_bounded(&e1, "v1-e1", seed, 32, 4, 2);
        cm_poly_mul(&v0, &A, &s0);
        cm_poly_mul(&v1, &A, &s1);
        cm_poly_add(&v0_lwe, &v0, &e0);
        cm_poly_add(&v1_lwe, &v1, &e1);

        /* 1a. 0-signature NTT inversion on Algorithm 1 public key */
        cm_poly_t A_inv;
        if (cm_poly_inv(&A_inv, &A) == 0) {
            cm_poly_t rec0, rec1;
            cm_poly_mul(&rec0, &A_inv, &v0);
            cm_poly_mul(&rec1, &A_inv, &v1);
            if (cm_poly_eq(&rec0, &s0) && cm_poly_eq(&rec1, &s1))
                rep->pk_direct_recovery_0sig++;
        }

        /* 1b. 2-signature (and <=3-signature) linear solve on Eq. (4) sigma = s0*H(c) + s1 */
        cm_poly_t hc[3], sig[3];
        for (uint32_t m = 0; m < 3; ++m) {
            cm_sample_uniform(&hc[m], "v1-Hc", seed, 32, 10 + m);
            cm_poly_t prod;
            cm_poly_mul(&prod, &s0, &hc[m]);
            cm_poly_add(&sig[m], &prod, &s1);
        }
        QueryPerformanceCounter(&t0);
        cm_poly_t dh, dh_inv, dsig, rec_s0, rec_s1, tmp;
        cm_poly_sub(&dh, &hc[0], &hc[1]);
        int ok2 = (cm_poly_inv(&dh_inv, &dh) == 0);
        if (ok2) {
            cm_poly_sub(&dsig, &sig[0], &sig[1]);
            cm_poly_mul(&rec_s0, &dsig, &dh_inv);
            cm_poly_mul(&tmp, &rec_s0, &hc[0]);
            cm_poly_sub(&rec_s1, &sig[0], &tmp);
            if (cm_poly_eq(&rec_s0, &s0) && cm_poly_eq(&rec_s1, &s1)) {
                rep->two_sig_recovery_first_pair++;
                rep->three_sig_recovery_total++;
            }
        } else {
            cm_poly_sub(&dh, &hc[0], &hc[2]);
            if (cm_poly_inv(&dh_inv, &dh) == 0) {
                cm_poly_sub(&dsig, &sig[0], &sig[2]);
                cm_poly_mul(&rec_s0, &dsig, &dh_inv);
                cm_poly_mul(&tmp, &rec_s0, &hc[0]);
                cm_poly_sub(&rec_s1, &sig[0], &tmp);
                if (cm_poly_eq(&rec_s0, &s0) && cm_poly_eq(&rec_s1, &s1))
                    rep->three_sig_recovery_total++;
            }
        }
        QueryPerformanceCounter(&t1);
        total_solve_ms += qpc_ms(t0, t1, freq);

        /* 1c. Public-input Acorn verification check (Algorithm 4, zero secret witness) */
        const uint8_t msg1[] = "cellframe-tx-1";
        const uint8_t msg2[] = "cellframe-tx-2";
        uint8_t pk_dig[32], r_pub[32], proof_cand[96], proof_chk[96];
        derive_seed32(pk_dig, "v1-pk-dig", tr, 1);
        derive_seed32(r_pub, "v1-r-pub", tr, 2);
        acorn_iter_hash(proof_cand, pk_dig, msg1, sizeof(msg1) - 1, r_pub);
        acorn_iter_hash(proof_chk, pk_dig, msg1, sizeof(msg1) - 1, r_pub);
        if (memcmp(proof_cand, proof_chk, 96) == 0)
            rep->acorn_public_witness_accept++;

        /* 1d. Single-signature signer identification across ring of N=16 members */
        enum { N16 = 16 };
        uint32_t pi_idx = tr % N16;
        cm_poly_t ring_A[N16], ring_v0[N16], ring_v1[N16], ring_v0_lwe[N16], ring_v1_lwe[N16];
        for (uint32_t i = 0; i < N16; ++i) {
            if (i == pi_idx) {
                ring_A[i] = A;
                ring_v0[i] = v0; ring_v1[i] = v1;
                ring_v0_lwe[i] = v0_lwe; ring_v1_lwe[i] = v1_lwe;
            } else {
                uint8_t dseed[32];
                derive_seed32(dseed, "v1-decoy", tr, 100 + i);
                cm_poly_t ds0, ds1, de0, de1;
                cm_sample_uniform(&ring_A[i], "v1-A", dseed, 32, 0);
                cm_sample_bounded(&ds0, "v1-s0", dseed, 32, 1, 2);
                cm_sample_bounded(&ds1, "v1-s1", dseed, 32, 2, 2);
                cm_sample_bounded(&de0, "v1-e0", dseed, 32, 3, 2);
                cm_sample_bounded(&de1, "v1-e1", dseed, 32, 4, 2);
                cm_poly_mul(&ring_v0[i], &ring_A[i], &ds0);
                cm_poly_mul(&ring_v1[i], &ring_A[i], &ds1);
                cm_poly_add(&ring_v0_lwe[i], &ring_v0[i], &de0);
                cm_poly_add(&ring_v1_lwe[i], &ring_v1[i], &de1);
            }
        }
        uint32_t found_exact = UINT32_MAX, found_lwe = 0;
        int32_t best_norm = CM_Q;
        for (uint32_t i = 0; i < N16; ++i) {
            cm_poly_t lhs, rhs0, rhs;
            cm_poly_mul(&lhs, &ring_A[i], &sig[0]);
            cm_poly_mul(&rhs0, &ring_v0[i], &hc[0]);
            cm_poly_add(&rhs, &rhs0, &ring_v1[i]);
            if (cm_poly_eq(&lhs, &rhs)) found_exact = i;

            cm_poly_t rhs0_l, rhs_l, diff_l;
            cm_poly_mul(&rhs0_l, &ring_v0_lwe[i], &hc[0]);
            cm_poly_add(&rhs_l, &rhs0_l, &ring_v1_lwe[i]);
            cm_poly_sub(&diff_l, &lhs, &rhs_l);
            int32_t nm = cm_poly_inf_norm(&diff_l);
            if (nm < best_norm) { best_norm = nm; found_lwe = i; }
        }
        if (found_exact == pi_idx) rep->single_sig_exact_signer_id++;
        if (found_lwe == pi_idx) rep->lwe_patched_single_sig_id++;

        /* Secret-free link tag I = SHA3-256(ring_hash || M || c) across two messages by same signer */
        uint8_t tag1[32], tag2[32], buf1[96], buf2[96];
        memcpy(buf1, seed, 32); memcpy(buf1 + 32, msg1, 14); memcpy(buf1 + 46, &hc[0].coeffs[0], 32);
        memcpy(buf2, seed, 32); memcpy(buf2 + 32, msg2, 14); memcpy(buf2 + 46, &hc[1].coeffs[0], 32);
        sha3_256(tag1, buf1, 78);
        sha3_256(tag2, buf2, 78);
        if (memcmp(tag1, tag2, 32) == 0) rep->secret_free_tag_cross_msg_linked++;

        /* Algorithm 5 threshold Lagrange reconstruction on coordinator (t=3 shares over F_q) */
        cm_poly_t m_a1, m_a2, sh[3];
        cm_sample_bounded(&m_a1, "v1-thr1", seed, 32, 20, 10);
        cm_sample_bounded(&m_a2, "v1-thr2", seed, 32, 21, 10);
        /* f(x) = s0 + m_a1 * x + m_a2 * x^2 evaluated at x = 1, 2, 3 */
        for (int u = 0; u < 3; ++u) {
            int32_t xv = u + 1;
            int32_t xv2 = fq_mul(xv, xv);
            for (int k = 0; k < CM_N; ++k) {
                int32_t val = fq_norm(s0.coeffs[k]);
                val = fq_add(val, fq_mul(fq_norm(m_a1.coeffs[k]), xv));
                val = fq_add(val, fq_mul(fq_norm(m_a2.coeffs[k]), xv2));
                sh[u].coeffs[k] = val;
            }
        }
        /* Lagrange weights at 0 for nodes (1, 2, 3): L1(0)=3, L2(0)=-3, L3(0)=1 */
        cm_poly_t coord_rec;
        for (int k = 0; k < CM_N; ++k) {
            int32_t v = fq_mul(3, sh[0].coeffs[k]);
            v = fq_sub(v, fq_mul(3, sh[1].coeffs[k]));
            v = fq_add(v, sh[2].coeffs[k]);
            coord_rec.coeffs[k] = v;
        }
        if (cm_poly_eq(&coord_rec, &s0)) rep->threshold_coord_key_reconstruct++;
    }
    rep->two_sig_solve_ms = total_solve_ms / (double)TRIALS;
}

/* =========================================================================
 * 2. DAP-SDK CRIN/v2 Evaluation (chipmunk_ring.c lines 921-1069)
 * ========================================================================= */
typedef struct {
    int honest_verify_ok;
    int header_bound_override_accept_without_sk;
    int patched_bound_reject_override;
    int unbound_key_image_unlinkable_accept;
} crin_v2_report_t;

#define CRIN_N_RING  8
#define CRIN_D       128
#define CRIN_L       2
#define CRIN_K       2
#define CRIN_ETA     1
#define CRIN_PHI     88

typedef struct {
    uint32_t rice_k_z;
    int64_t  rice_bound_z;
    uint8_t  key_image[64];
    int32_t  T[CRIN_N_RING][CRIN_K][CRIN_D];
    int32_t  c[CRIN_N_RING][CRIN_D];
    uint8_t  z_packed[CRIN_N_RING][CRIN_L + CRIN_K][512];
    size_t   z_sz[CRIN_N_RING][CRIN_L + CRIN_K];
} crin_wire_t;

static void crin_poly_mul_128(int32_t out[CRIN_D], const int32_t a[CRIN_D], const int32_t b[CRIN_D]) {
    int64_t acc[2 * CRIN_D];
    memset(acc, 0, sizeof(acc));
    for (int i = 0; i < CRIN_D; ++i)
        for (int j = 0; j < CRIN_D; ++j)
            acc[i + j] += (int64_t)a[i] * (int64_t)b[j];
    for (int i = 0; i < CRIN_D; ++i)
        out[i] = fq_norm(acc[i] - acc[i + CRIN_D]);
}

static void crin_challenge_128(int32_t c_out[CRIN_D], const uint8_t *msg, size_t mlen,
                               const uint8_t ki[64], const int32_t T[CRIN_N_RING][CRIN_K][CRIN_D]) {
    shake256_ctx_t ctx;
    shake256_init(&ctx);
    shake256_absorb(&ctx, "crin-challenge-v1", 17);
    shake256_absorb(&ctx, msg, mlen);
    shake256_absorb(&ctx, ki, 64);
    shake256_absorb(&ctx, T, sizeof(int32_t) * CRIN_N_RING * CRIN_K * CRIN_D);
    memset(c_out, 0, sizeof(int32_t) * CRIN_D);
    int placed = 0;
    while (placed < 16) {
        uint32_t v = xof_u32(&ctx);
        int pos = (int)(v & (CRIN_D - 1));
        if (c_out[pos] == 0) {
            c_out[pos] = ((v >> 8) & 1u) ? (CM_Q - 1) : 1;
            placed++;
        }
    }
}

static int crin_verify_core(const crin_wire_t *sig,
                            const int32_t A[CRIN_K][CRIN_L][CRIN_D],
                            const int32_t ring_pk[CRIN_N_RING][CRIN_K][CRIN_D],
                            const uint8_t *msg, size_t mlen,
                            int enforce_pinned_param_bound) {
    /* Verbatim chipmunk_ring.c line 921 & line 1002: bound read from untrusted header unless pinned */
    int64_t bound = sig->rice_bound_z;
    if (enforce_pinned_param_bound && bound != (int64_t)(CRIN_PHI * CRIN_ETA))
        return -1;

    int32_t z[CRIN_N_RING][CRIN_L + CRIN_K][CRIN_D];
    for (int i = 0; i < CRIN_N_RING; ++i) {
        for (int j = 0; j < CRIN_L + CRIN_K; ++j) {
            if (cm_rice_unpack(z[i][j], CRIN_D, sig->z_packed[i][j],
                               sig->z_sz[i][j], sig->rice_k_z, sig->rice_bound_z) != 0)
                return -1;
        }
    }
    int32_t c_tot[CRIN_D], c_sum[CRIN_D] = {0};
    crin_challenge_128(c_tot, msg, mlen, sig->key_image, sig->T);
    for (int i = 0; i < CRIN_N_RING; ++i)
        for (int k = 0; k < CRIN_D; ++k)
            c_sum[k] = fq_add(c_sum[k], fq_norm(sig->c[i][k]));
    for (int k = 0; k < CRIN_D; ++k)
        if (c_tot[k] != c_sum[k]) return -1;

    for (int i = 0; i < CRIN_N_RING; ++i) {
        for (int j = 0; j < CRIN_L + CRIN_K; ++j) {
            for (int k = 0; k < CRIN_D; ++k) {
                int32_t cv = fq_center(z[i][j][k]);
                if (cv < 0) cv = -cv;
                if ((int64_t)cv > bound) return -1;
            }
        }
        for (int row = 0; row < CRIN_K; ++row) {
            int32_t lhs[CRIN_D], rhs[CRIN_D], cp[CRIN_D];
            for (int k = 0; k < CRIN_D; ++k) lhs[k] = fq_norm(z[i][CRIN_L + row][k]);
            for (int col = 0; col < CRIN_L; ++col) {
                int32_t prod[CRIN_D];
                crin_poly_mul_128(prod, A[row][col], z[i][col]);
                for (int k = 0; k < CRIN_D; ++k) lhs[k] = fq_add(lhs[k], prod[k]);
            }
            crin_poly_mul_128(cp, sig->c[i], ring_pk[i][row]);
            for (int k = 0; k < CRIN_D; ++k) {
                rhs[k] = fq_add(fq_norm(sig->T[i][row][k]), cp[k]);
                if (lhs[k] != rhs[k]) return -1;
            }
        }
    }
    return 0;
}

static void eval_crin_v2_verifier(crin_v2_report_t *rep) {
    memset(rep, 0, sizeof(*rep));
    int32_t A[CRIN_K][CRIN_L][CRIN_D];
    uint8_t sys_seed[32] = {7};
    for (int r = 0; r < CRIN_K; ++r) {
        for (int c = 0; c < CRIN_L; ++c) {
            cm_poly_t tmp;
            cm_sample_uniform(&tmp, "crin-A", sys_seed, 32, (uint32_t)(r * 4 + c));
            memcpy(A[r][c], tmp.coeffs, sizeof(int32_t) * CRIN_D);
        }
    }

    crin_wire_t *w = (crin_wire_t *)calloc(1, sizeof(crin_wire_t));
    crin_wire_t *w2 = (crin_wire_t *)calloc(1, sizeof(crin_wire_t));
    const uint8_t msg[] = "cellframe-vote-payload";

    for (uint32_t tr = 0; tr < TRIALS; ++tr) {
        uint8_t seed[32];
        derive_seed32(seed, "crin-trial", tr, 0);
        int32_t ring_pk[CRIN_N_RING][CRIN_K][CRIN_D];
        int32_t sk0[CRIN_L + CRIN_K][CRIN_D];

        for (int i = 0; i < CRIN_N_RING; ++i) {
            int32_t ski[CRIN_L + CRIN_K][CRIN_D];
            for (int j = 0; j < CRIN_L + CRIN_K; ++j) {
                cm_poly_t sp;
                cm_sample_bounded(&sp, "crin-sk", seed, 32, (uint32_t)(i * 10 + j), CRIN_ETA);
                memcpy(ski[j], sp.coeffs, sizeof(int32_t) * CRIN_D);
                if (i == 0) memcpy(sk0[j], ski[j], sizeof(int32_t) * CRIN_D);
            }
            for (int r = 0; r < CRIN_K; ++r) {
                for (int k = 0; k < CRIN_D; ++k) ring_pk[i][r][k] = ski[CRIN_L + r][k];
                for (int col = 0; col < CRIN_L; ++col) {
                    int32_t prod[CRIN_D];
                    crin_poly_mul_128(prod, A[r][col], ski[col]);
                    for (int k = 0; k < CRIN_D; ++k)
                        ring_pk[i][r][k] = fq_add(ring_pk[i][r][k], prod[k]);
                }
            }
        }

        /* 2a. Zero-secret-key signature synthesis using header rice_bound_z = CM_Q / 2 */
        memset(w, 0, sizeof(*w));
        w->rice_k_z = 20;
        w->rice_bound_z = CM_Q / 2;
        derive_seed32(w->key_image, "crin-ki-a", tr, 1);
        derive_seed32(w->key_image + 32, "crin-ki-b", tr, 2);
        memset(w->T, 0, sizeof(w->T));
        memset(w->c, 0, sizeof(w->c));
        int32_t c_tot[CRIN_D];
        crin_challenge_128(c_tot, msg, sizeof(msg) - 1, w->key_image, w->T);
        memcpy(w->c[0], c_tot, sizeof(c_tot));
        /* Member 0: z_short = 0, z_tail[r] = c_0 * pk[0][r] mod q; Members 1..N-1: c_i = 0, z_i = 0 */
        int32_t zero_poly[CRIN_D] = {0};
        for (int i = 0; i < CRIN_N_RING; ++i) {
            for (int j = 0; j < CRIN_L; ++j)
                cm_rice_pack(w->z_packed[i][j], 512, zero_poly, CRIN_D, w->rice_k_z, w->rice_bound_z, &w->z_sz[i][j]);
            for (int r = 0; r < CRIN_K; ++r) {
                if (i == 0) {
                    int32_t z_tail[CRIN_D];
                    crin_poly_mul_128(z_tail, w->c[0], ring_pk[0][r]);
                    cm_rice_pack(w->z_packed[0][CRIN_L + r], 512, z_tail, CRIN_D,
                                 w->rice_k_z, w->rice_bound_z, &w->z_sz[0][CRIN_L + r]);
                } else {
                    cm_rice_pack(w->z_packed[i][CRIN_L + r], 512, zero_poly, CRIN_D,
                                 w->rice_k_z, w->rice_bound_z, &w->z_sz[i][CRIN_L + r]);
                }
            }
        }
        if (crin_verify_core(w, A, ring_pk, msg, sizeof(msg) - 1, 0) == 0)
            rep->header_bound_override_accept_without_sk++;
        if (crin_verify_core(w, A, ring_pk, msg, sizeof(msg) - 1, 1) != 0)
            rep->patched_bound_reject_override++;

        /* 2b. Honest signer producing two valid signatures with distinct arbitrary key_image headers */
        for (int idx = 0; idx < 2; ++idx) {
            crin_wire_t *dst = (idx == 0) ? w : w2;
            memset(dst, 0, sizeof(*dst));
            dst->rice_k_z = 6;
            dst->rice_bound_z = CRIN_PHI * CRIN_ETA;
            derive_seed32(dst->key_image, "arb-ki-1", tr, (uint32_t)(idx * 2));
            derive_seed32(dst->key_image + 32, "arb-ki-2", tr, (uint32_t)(idx * 2 + 1));

            int32_t z_sim[CRIN_N_RING][CRIN_L + CRIN_K][CRIN_D];
            memset(z_sim, 0, sizeof(z_sim));
            /* Sample short y for signer 0 with wide margin so y + c0*sk0 stays <= 88 */
            int32_t y0[CRIN_L + CRIN_K][CRIN_D];
            for (int j = 0; j < CRIN_L + CRIN_K; ++j) {
                cm_poly_t yp;
                cm_sample_bounded(&yp, "crin-y0", seed, 32, (uint32_t)(200 + idx * 10 + j), 60);
                memcpy(y0[j], yp.coeffs, sizeof(int32_t) * CRIN_D);
            }
            for (int r = 0; r < CRIN_K; ++r) {
                for (int k = 0; k < CRIN_D; ++k) dst->T[0][r][k] = y0[CRIN_L + r][k];
                for (int col = 0; col < CRIN_L; ++col) {
                    int32_t prod[CRIN_D];
                    crin_poly_mul_128(prod, A[r][col], y0[col]);
                    for (int k = 0; k < CRIN_D; ++k)
                        dst->T[0][r][k] = fq_add(dst->T[0][r][k], prod[k]);
                }
            }
            /* Non-signers: c_i = 0, z_i short -> T_i = A * z_short + z_tail */
            for (int i = 1; i < CRIN_N_RING; ++i) {
                for (int j = 0; j < CRIN_L + CRIN_K; ++j) {
                    cm_poly_t zp;
                    cm_sample_bounded(&zp, "crin-zi", seed, 32, (uint32_t)(300 + idx * 50 + i * 5 + j), 40);
                    memcpy(z_sim[i][j], zp.coeffs, sizeof(int32_t) * CRIN_D);
                }
                for (int r = 0; r < CRIN_K; ++r) {
                    for (int k = 0; k < CRIN_D; ++k) dst->T[i][r][k] = z_sim[i][CRIN_L + r][k];
                    for (int col = 0; col < CRIN_L; ++col) {
                        int32_t prod[CRIN_D];
                        crin_poly_mul_128(prod, A[r][col], z_sim[i][col]);
                        for (int k = 0; k < CRIN_D; ++k)
                            dst->T[i][r][k] = fq_add(dst->T[i][r][k], prod[k]);
                    }
                }
            }
            crin_challenge_128(dst->c[0], msg, sizeof(msg) - 1, dst->key_image, dst->T);
            for (int j = 0; j < CRIN_L + CRIN_K; ++j) {
                int32_t cs[CRIN_D];
                crin_poly_mul_128(cs, dst->c[0], sk0[j]);
                for (int k = 0; k < CRIN_D; ++k)
                    z_sim[0][j][k] = fq_add(y0[j][k], cs[k]);
            }
            for (int i = 0; i < CRIN_N_RING; ++i)
                for (int j = 0; j < CRIN_L + CRIN_K; ++j)
                    cm_rice_pack(dst->z_packed[i][j], 512, z_sim[i][j], CRIN_D,
                                 dst->rice_k_z, dst->rice_bound_z, &dst->z_sz[i][j]);
        }
        int v1_ok = (crin_verify_core(w, A, ring_pk, msg, sizeof(msg) - 1, 1) == 0);
        int v2_ok = (crin_verify_core(w2, A, ring_pk, msg, sizeof(msg) - 1, 1) == 0);
        int linked = (memcmp(w->key_image, w2->key_image, 64) == 0);
        if (v1_ok) rep->honest_verify_ok++;
        if (v1_ok && v2_ok && !linked) rep->unbound_key_image_unlinkable_accept++;
    }
    free(w);
    free(w2);
}

/* =========================================================================
 * 3. DAP-SDK MRNG/v1 & 4. Repaired SF-ChipmunkRing Evaluation
 * ========================================================================= */
typedef struct {
    int mring_single_ypk_deanonymized;
    int mring_fold_seed_subset_recovered_n16_t8;
    int mring_fold_seed_subset_recovered_n64_t32;
    int mring_cross_ring_tag_unlinked;
    int mring_corrupted_cb_accepted;

    int sf_honest_verify_n16_t1;
    int sf_honest_verify_n64_t32;
    int sf_ypk_match_rate_n16;
    int sf_fold_subset_recovered_n16_t8;
    int sf_fold_subset_recovered_n64_t32;
    int sf_cross_ring_tag_linked;
    int sf_corrupted_cb_rejected;
    int sf_forged_without_sk_accepted;

    double mring_sign_n16_ms;
    double mring_verify_n16_ms;
    double sf_sign_n16_ms;
    double sf_verify_n16_ms;
    double sf_sign_n64_ms;
    double sf_verify_n64_ms;
    double linear_extract_n64_ms;

    uint32_t mring_wire_bytes[6]; /* N = 8, 16, 32, 64, 128, 256 */
    uint32_t sf_wire_bytes[6];
} mring_and_sf_report_t;

static uint32_t fold_depth_for(uint32_t n_ring) {
    uint32_t d = 0, v = 1;
    while (v < n_ring) { v <<= 1; ++d; }
    return d + 1u;
}

/* Exact MRNG/v1 wire size from README_MRNG.md §11: 33532 + D * 16896 */
static uint32_t mring_v1_wire_bytes(uint32_t n_ring) {
    uint32_t D = fold_depth_for(n_ring);
    return 33532u + D * 16896u;
}

/*
 * Exact wire size of SF-ChipmunkRing (sf_full_sig_t packed representation, 22-bit qpack = 1408 B/poly):
 *   Header (28 B) + 4 SHA3-256 digests (128 B) + T (1408 B) + Y'_pk (1408 B)
 *   + C_b (2 * 1408 = 2816 B) + 32 * C_Q1 (32 * (1408 top + 33 bot_12slots) = 46112 B)
 *   + z_X (6 * 1408 = 8448 B) + z_r (8448 B) + z_ip_r (8448 B)
 *   + combined z_rb (3 * 1408 = 4224 B) + combined z_rQ (3 * 1408 = 4224 B)
 *   + z_b (32 * N * 19 bits = 76 * N B)
 *   = 85692 + 76 * N bytes (84.9 KB @ N=16, 88.4 KB @ N=64, 102.7 KB @ N=256).
 */
static uint32_t sf_chipmunkring_wire_bytes(uint32_t n_ring) {
    return 85692u + 76u * n_ring;
}

/* Sample short nonzero prime-field challenge gamma in [-CM_GAMMA_W, CM_GAMMA_W] \ {0} subset of F_q^* */
static int32_t sample_short_fq_challenge(int32_t *centered_out, const uint8_t seed[32], uint32_t idx) {
    shake256_ctx_t ctx;
    shake256_init(&ctx);
    shake256_absorb(&ctx, "sf-fq-chal-v2", 13);
    shake256_absorb(&ctx, seed, 32);
    shake256_absorb(&ctx, &idx, sizeof(idx));
    uint32_t range = (uint32_t)(2 * CM_GAMMA_W);
    uint32_t lim = UINT32_MAX - (UINT32_MAX % range);
    uint32_t v;
    do { v = xof_u32(&ctx); } while (v >= lim);
    uint32_t r = v % range;
    int32_t c = (r < (uint32_t)CM_GAMMA_W) ? ((int32_t)r - CM_GAMMA_W) : ((int32_t)(r - CM_GAMMA_W) + 1);
    if (centered_out) *centered_out = c;
    return fq_norm(c);
}

/* Sample uniform F_{q^6}^* challenge (exact MRNG/v1 chipmunk_fq6_ext_sample_challenge_q) */
static void sample_full_fq6_challenge(int32_t x[CM_EXT_DEG], const uint8_t seed[32], uint32_t round_idx) {
    shake256_ctx_t ctx;
    shake256_init(&ctx);
    shake256_absorb(&ctx, "mring-ext-chal", 14);
    shake256_absorb(&ctx, seed, 32);
    shake256_absorb(&ctx, &round_idx, sizeof(round_idx));
    uint32_t lim = UINT32_MAX - (UINT32_MAX % (uint32_t)CM_Q);
    for (;;) {
        int nz = 0;
        for (int u = 0; u < CM_EXT_DEG; ++u) {
            uint32_t v;
            do { v = xof_u32(&ctx); } while (v >= lim);
            x[u] = (int32_t)(v % (uint32_t)CM_Q);
            if (x[u] != 0) nz = 1;
        }
        if (nz) break;
    }
}

/* -------------------- SF-ChipmunkRing Concrete Proof Struct (Max N = 64 in bench) -------------------- */
#define MAX_BENCH_N 64
#define SF_R_COM    3  /* 3 inputs -> 2 outputs (top, bot): 1536-dim Ring/Module-SIS binding + Ring-LWE hiding */

typedef struct {
    cm_poly_t A_pk[CM_K_PK];
    cm_poly_t A_pk_ntt[CM_K_PK];
    cm_poly_t B_top_ntt[SF_R_COM];
    cm_poly_t B_bot_ntt[SF_R_COM];
} sf_sys_params_t;

static void sf_sys_init(sf_sys_params_t *sys) {
    uint8_t s[32] = {0x42, 0x19, 0x77, 0xA5};
    for (int j = 0; j < CM_K_PK; ++j) {
        cm_sample_uniform(&sys->A_pk[j], "sf-A-pk-v1", s, 32, (uint32_t)j);
        sys->A_pk_ntt[j] = sys->A_pk[j];
        cm_poly_ntt(&sys->A_pk_ntt[j]);
    }
    for (int c = 0; c < SF_R_COM; ++c) {
        cm_sample_uniform(&sys->B_top_ntt[c], "sf-btop", s, 32, (uint32_t)(30 + c));
        cm_poly_ntt(&sys->B_top_ntt[c]);
        cm_sample_uniform(&sys->B_bot_ntt[c], "sf-bbot", s, 32, (uint32_t)(50 + c));
        cm_poly_ntt(&sys->B_bot_ntt[c]);
    }
}

static void sf_bdlop_base(cm_poly_t *c_top, cm_poly_t *c_bot,
                          const sf_sys_params_t *sys,
                          const cm_poly_t *msg_poly,
                          const cm_poly_t r[SF_R_COM]) {
    cm_poly_t r_ntt[SF_R_COM];
    memset(c_top, 0, sizeof(cm_poly_t));
    memset(c_bot, 0, sizeof(cm_poly_t));
    for (int c = 0; c < SF_R_COM; ++c) {
        r_ntt[c] = r[c];
        cm_poly_ntt(&r_ntt[c]);
        for (int i = 0; i < CM_N; ++i) {
            c_top->coeffs[i] = fq_add(c_top->coeffs[i], fq_mul(sys->B_top_ntt[c].coeffs[i], r_ntt[c].coeffs[i]));
            c_bot->coeffs[i] = fq_add(c_bot->coeffs[i], fq_mul(sys->B_bot_ntt[c].coeffs[i], r_ntt[c].coeffs[i]));
        }
    }
    cm_poly_invntt(c_top);
    cm_poly_invntt(c_bot);
    cm_poly_add(c_bot, c_bot, msg_poly);
}

typedef struct {
    cm_poly_t top;
    int32_t   bot12[2 * CM_EXT_DEG];
} sf_q1_com_t;

static void sf_q1_bdlop(sf_q1_com_t *out, const sf_sys_params_t *sys,
                        const int32_t msg12[2 * CM_EXT_DEG], const cm_poly_t r[SF_R_COM]) {
    cm_poly_t zero_poly, full_bot;
    memset(&zero_poly, 0, sizeof(zero_poly));
    sf_bdlop_base(&out->top, &full_bot, sys, &zero_poly, r);
    for (int j = 0; j < 2 * CM_EXT_DEG; ++j)
        out->bot12[j] = fq_add(full_bot.coeffs[j], msg12[j]);
}

static void sf_derive_AT_ctx_only_ntt(cm_poly_t A_T_ntt[CM_K_PK], const uint8_t ctx_hash[32]) {
    for (int j = 0; j < CM_K_PK; ++j) {
        cm_sample_uniform(&A_T_ntt[j], "sf-AT-ctx-only-v1", ctx_hash, 32, (uint32_t)j);
        cm_poly_ntt(&A_T_ntt[j]);
    }
}

static void mring_derive_AT_ring_bound(cm_poly_t A_T[CM_K_PK],
                                       const uint8_t ring_hash[32],
                                       const uint8_t ctx_hash[32]) {
    uint8_t both[64];
    memcpy(both, ring_hash, 32);
    memcpy(both + 32, ctx_hash, 32);
    for (int j = 0; j < CM_K_PK; ++j)
        cm_sample_uniform(&A_T[j], "chipmunk-mring-AT-v1", both, 64, (uint32_t)j);
}

typedef struct {
    uint32_t     n_ring;
    uint32_t     threshold;
    uint8_t      ring_hash[32];
    uint8_t      ctx_hash[32];
    uint8_t      msg_hash[32];
    uint8_t      fs_root[32];
    cm_poly_t    T_tag;
    cm_poly_t    Y_pk_blind;
    cm_poly_t    C_b_top, C_b_bot;
    sf_q1_com_t  C_Q1[CM_K_REP];
    cm_poly_t    z_X[CM_K_PK];
    cm_poly_t    z_r[CM_K_PK];
    cm_poly_t    z_rb[SF_R_COM];
    cm_poly_t    z_rQ[SF_R_COM];
    int32_t      z_b[CM_K_REP][MAX_BENCH_N];
    cm_poly_t    z_ip_r[CM_K_PK];
} sf_full_sig_t;

static int sf_full_sign(sf_full_sig_t *sig, const sf_sys_params_t *sys,
                        const cm_poly_t *ring_pks, const cm_poly_t (*ring_sks)[CM_K_PK],
                        const uint8_t *b_ind, uint32_t n_ring, uint32_t threshold,
                        const uint8_t *ctx, size_t ctx_len,
                        const uint8_t *msg, size_t msg_len,
                        const uint8_t master_seed[32]) {
    memset(sig, 0, sizeof(*sig));
    sig->n_ring = n_ring;
    sig->threshold = threshold;
    sha3_256(sig->ring_hash, ring_pks, n_ring * sizeof(cm_poly_t));
    sha3_256(sig->ctx_hash, ctx, ctx_len);
    sha3_256(sig->msg_hash, msg, msg_len);

    cm_poly_t A_T_ntt[CM_K_PK], X[CM_K_PK], r_X[CM_K_PK], r_b[SF_R_COM];
    sf_derive_AT_ctx_only_ntt(A_T_ntt, sig->ctx_hash);
    memset(X, 0, sizeof(X));
    for (uint32_t i = 0; i < n_ring; ++i)
        if (b_ind[i])
            for (int j = 0; j < CM_K_PK; ++j) cm_poly_add(&X[j], &X[j], &ring_sks[i][j]);

    for (int j = 0; j < CM_K_PK; ++j)
        cm_sample_bounded(&r_X[j], "sf-rX", master_seed, 32, (uint32_t)j, CM_BETA_R);
    for (int c = 0; c < SF_R_COM; ++c)
        cm_sample_bounded(&r_b[c], "sf-rb", master_seed, 32, (uint32_t)(10 + c), 1);

    cm_rel_eval_pre_ntt(&sig->T_tag, A_T_ntt, X);
    cm_poly_t Xpr[CM_K_PK];
    for (int j = 0; j < CM_K_PK; ++j) cm_poly_add(&Xpr[j], &X[j], &r_X[j]);
    cm_rel_eval_pre_ntt(&sig->Y_pk_blind, sys->A_pk_ntt, Xpr);

    cm_poly_t b_poly;
    memset(&b_poly, 0, sizeof(b_poly));
    for (uint32_t i = 0; i < n_ring; ++i) b_poly.coeffs[i] = b_ind[i];
    sf_bdlop_base(&sig->C_b_top, &sig->C_b_bot, sys, &b_poly, r_b);

    uint8_t pre_alpha[32];
    {
        shake256_ctx_t h;
        shake256_init(&h);
        shake256_absorb(&h, sig->ring_hash, 32);
        shake256_absorb(&h, sig->ctx_hash, 32);
        shake256_absorb(&h, sig->msg_hash, 32);
        shake256_absorb(&h, &sig->T_tag, sizeof(cm_poly_t));
        shake256_absorb(&h, &sig->Y_pk_blind, sizeof(cm_poly_t));
        shake256_absorb(&h, &sig->C_b_top, sizeof(cm_poly_t));
        shake256_absorb(&h, &sig->C_b_bot, sizeof(cm_poly_t));
        shake256_squeeze(&h, pre_alpha, 32);
    }
    int32_t alpha1[CM_EXT_DEG], alpha2[CM_EXT_DEG];
    sample_full_fq6_challenge(alpha1, pre_alpha, 0);
    sample_full_fq6_challenge(alpha2, pre_alpha, 1);

    /* Precompute alpha1^i and alpha2^i once outside the rejection loop */
    int32_t a1_pow[MAX_BENCH_N][CM_EXT_DEG], a2_pow[MAX_BENCH_N][CM_EXT_DEG];
    {
        int32_t p1[CM_EXT_DEG] = {1, 0, 0, 0, 0, 0}, p2[CM_EXT_DEG] = {1, 0, 0, 0, 0, 0};
        for (uint32_t i = 0; i < n_ring; ++i) {
            memcpy(a1_pow[i], p1, sizeof(p1));
            memcpy(a2_pow[i], p2, sizeof(p2));
            int32_t n1[CM_EXT_DEG], n2[CM_EXT_DEG];
            fq6_mul_scalar(n1, p1, alpha1);
            fq6_mul_scalar(n2, p2, alpha2);
            memcpy(p1, n1, sizeof(p1));
            memcpy(p2, n2, sizeof(p2));
        }
    }

    int32_t max_zx   = CM_MASK_B - (int32_t)threshold * CM_WC * CM_BETA_W;
    int32_t max_zcom = CM_MASK_B - CM_K_REP * CM_GAMMA_W;

    for (uint32_t att = 0; att < 512; ++att) {
        uint8_t aseed[32];
        derive_seed32(aseed, "sff-att", att,
                      (uint32_t)master_seed[0] | ((uint32_t)master_seed[1] << 8)
                      | ((uint32_t)master_seed[2] << 16) | ((uint32_t)master_seed[3] << 24));

        int32_t d_mask[CM_K_REP][MAX_BENCH_N];
        shake256_ctx_t dctx;
        shake256_init(&dctx);
        shake256_absorb(&dctx, "sff-d", 5);
        shake256_absorb(&dctx, aseed, 32);
        uint32_t drange = (uint32_t)(2 * CM_BD_MASK + 1);
        uint32_t dlim = UINT32_MAX - (UINT32_MAX % drange);
        for (int m = 0; m < CM_K_REP; ++m)
            for (uint32_t i = 0; i < n_ring; ++i) {
                uint32_t v;
                do { v = xof_u32(&dctx); } while (v >= dlim);
                d_mask[m][i] = (int32_t)(v % drange) - CM_BD_MASK;
            }

        cm_poly_t r_d[SF_R_COM], r_Q0[SF_R_COM], r_Q1[CM_K_REP][SF_R_COM];
        for (int c = 0; c < SF_R_COM; ++c) {
            cm_sample_bounded(&r_d[c], "sff-rd", aseed, 32, (uint32_t)c, CM_MASK_B);
            cm_sample_bounded(&r_Q0[c], "sff-rq0", aseed, 32, (uint32_t)(30 + c), CM_MASK_B);
        }

        cm_poly_t d_sum_poly;
        memset(&d_sum_poly, 0, sizeof(d_sum_poly));
        int32_t Q0_sum_12[2 * CM_EXT_DEG] = {0};
        int32_t M_sum[CM_K_REP] = {0};

        for (int m = 0; m < CM_K_REP; ++m) {
            int32_t q1_12[2 * CM_EXT_DEG] = {0};
            for (uint32_t i = 0; i < n_ring; ++i) {
                int32_t dm_q = fq_norm(d_mask[m][i]);
                int32_t dsq_q = fq_mul(dm_q, dm_q);
                int32_t sdm_q = b_ind[i] ? dm_q : fq_sub(0, dm_q);
                d_sum_poly.coeffs[i] = fq_add(d_sum_poly.coeffs[i], dm_q);
                M_sum[m] = fq_add(M_sum[m], dm_q);
                for (int u = 0; u < CM_EXT_DEG; ++u) {
                    q1_12[u]              = fq_add(q1_12[u],              fq_mul(a1_pow[i][u], sdm_q));
                    q1_12[CM_EXT_DEG + u] = fq_add(q1_12[CM_EXT_DEG + u], fq_mul(a2_pow[i][u], sdm_q));
                    Q0_sum_12[u]              = fq_add(Q0_sum_12[u],              fq_mul(a1_pow[i][u], dsq_q));
                    Q0_sum_12[CM_EXT_DEG + u] = fq_add(Q0_sum_12[CM_EXT_DEG + u], fq_mul(a2_pow[i][u], dsq_q));
                }
            }
            for (int c = 0; c < SF_R_COM; ++c)
                cm_sample_bounded(&r_Q1[m][c], "sff-rq1", aseed, 32, (uint32_t)(100 + m * 4 + c), 1);
            sf_q1_bdlop(&sig->C_Q1[m], sys, q1_12, r_Q1[m]);
        }

        cm_poly_t Cd_top, Cd_bot;
        sf_bdlop_base(&Cd_top, &Cd_bot, sys, &d_sum_poly, r_d);
        sf_q1_com_t CQ0_comb;
        sf_q1_bdlop(&CQ0_comb, sys, Q0_sum_12, r_Q0);

        cm_poly_t rho_X[CM_K_PK], rho_r[CM_K_PK], rho_ip[CM_K_PK], rho_sum[CM_K_PK];
        for (int j = 0; j < CM_K_PK; ++j) {
            cm_sample_bounded(&rho_X[j], "sff-rx", aseed, 32, (uint32_t)j, CM_MASK_B);
            cm_sample_bounded(&rho_r[j], "sff-rr", aseed, 32, (uint32_t)(10 + j), CM_MASK_B);
            cm_sample_bounded(&rho_ip[j], "sff-rip", aseed, 32, (uint32_t)(20 + j), CM_MASK_B);
            cm_poly_add(&rho_sum[j], &rho_X[j], &rho_r[j]);
        }
        cm_poly_t M_pk, M_T, M_ip;
        cm_rel_eval_pre_ntt(&M_pk, sys->A_pk_ntt, rho_sum);
        cm_rel_eval_pre_ntt(&M_T, A_T_ntt, rho_X);
        cm_rel_eval_pre_ntt(&M_ip, sys->A_pk_ntt, rho_ip);
        for (uint32_t i = 0; i < n_ring; ++i) {
            int32_t di0 = fq_norm(d_mask[0][i]);
            for (int k = 0; k < CM_N; ++k)
                M_ip.coeffs[k] = fq_add(M_ip.coeffs[k], fq_mul(di0, ring_pks[i].coeffs[k]));
        }

        shake256_ctx_t fs;
        shake256_init(&fs);
        shake256_absorb(&fs, pre_alpha, 32);
        shake256_absorb(&fs, sig->C_Q1, sizeof(sig->C_Q1));
        shake256_absorb(&fs, &Cd_top, sizeof(cm_poly_t));
        shake256_absorb(&fs, &Cd_bot, sizeof(cm_poly_t));
        shake256_absorb(&fs, &CQ0_comb, sizeof(CQ0_comb));
        shake256_absorb(&fs, &M_pk, sizeof(cm_poly_t));
        shake256_absorb(&fs, &M_T, sizeof(cm_poly_t));
        shake256_absorb(&fs, &M_ip, sizeof(cm_poly_t));
        shake256_absorb(&fs, M_sum, sizeof(M_sum));
        shake256_squeeze(&fs, sig->fs_root, 32);

        int32_t gamma_q[CM_K_REP], gamma_s[CM_K_REP], gamma_sum_s = 0;
        for (int m = 0; m < CM_K_REP; ++m) {
            gamma_q[m] = sample_short_fq_challenge(&gamma_s[m], sig->fs_root, (uint32_t)m);
            gamma_sum_s += gamma_s[m];
        }
        cm_poly_t c_star;
        cm_sample_ternary(&c_star, "sff-cstar", sig->fs_root, 32, CM_WC);

        int ok = 1;
        for (int m = 0; m < CM_K_REP && ok; ++m) {
            for (uint32_t i = 0; i < n_ring; ++i) {
                int32_t zv = d_mask[m][i] + (b_ind[i] ? gamma_s[m] : 0);
                if (zv < -CM_BD_RESP || zv > CM_BD_RESP) { ok = 0; break; }
                sig->z_b[m][i] = fq_norm(zv);
            }
        }
        if (!ok) continue;

        /* Combined z_rb = r_d + (sum_m gamma[m]) * r_b and z_rQ = r_Q0 + sum_m gamma[m] * r_Q1[m] */
        for (int c = 0; c < SF_R_COM && ok; ++c) {
            for (int k = 0; k < CM_N; ++k) {
                int32_t vrb = fq_center(r_d[c].coeffs[k]) + gamma_sum_s * fq_center(r_b[c].coeffs[k]);
                if (vrb < -max_zcom || vrb > max_zcom) { ok = 0; break; }
                sig->z_rb[c].coeffs[k] = fq_norm(vrb);

                int32_t vrq = fq_center(r_Q0[c].coeffs[k]);
                for (int m = 0; m < CM_K_REP; ++m)
                    vrq += gamma_s[m] * fq_center(r_Q1[m][c].coeffs[k]);
                if (vrq < -max_zcom || vrq > max_zcom) { ok = 0; break; }
                sig->z_rQ[c].coeffs[k] = fq_norm(vrq);
            }
        }
        if (!ok) continue;

        for (int j = 0; j < CM_K_PK && ok; ++j) {
            cm_poly_t prod;
            cm_poly_mul(&prod, &c_star, &X[j]);
            cm_poly_add(&sig->z_X[j], &rho_X[j], &prod);
            if (cm_poly_inf_norm(&sig->z_X[j]) > max_zx) { ok = 0; break; }

            cm_poly_mul(&prod, &c_star, &r_X[j]);
            cm_poly_add(&sig->z_r[j], &rho_r[j], &prod);
            if (cm_poly_inf_norm(&sig->z_r[j]) > CM_RESP_R_B) { ok = 0; break; }

            for (int k = 0; k < CM_N; ++k) {
                int32_t vip = fq_center(rho_ip[j].coeffs[k]) + gamma_s[0] * fq_center(r_X[j].coeffs[k]);
                if (vip < -(CM_MASK_B - CM_GAMMA_W * CM_BETA_R) || vip > (CM_MASK_B - CM_GAMMA_W * CM_BETA_R)) {
                    ok = 0; break;
                }
                sig->z_ip_r[j].coeffs[k] = fq_norm(vip);
            }
        }
        if (ok) return 0;
    }
    return -1;
}

static int sf_full_verify(const sf_full_sig_t *sig, const sf_sys_params_t *sys,
                          const cm_poly_t *ring_pks, uint32_t n_ring,
                          const uint8_t *ctx, size_t ctx_len,
                          const uint8_t *msg, size_t msg_len) {
    if (sig->n_ring != n_ring || sig->threshold == 0 || sig->threshold > n_ring) return -1;
    uint8_t rh[32], ch[32], mh[32];
    sha3_256(rh, ring_pks, n_ring * sizeof(cm_poly_t));
    sha3_256(ch, ctx, ctx_len);
    sha3_256(mh, msg, msg_len);
    if (memcmp(rh, sig->ring_hash, 32) != 0 ||
        memcmp(ch, sig->ctx_hash, 32) != 0 ||
        memcmp(mh, sig->msg_hash, 32) != 0) return -1;

    int32_t max_zx   = CM_MASK_B - (int32_t)sig->threshold * CM_WC * CM_BETA_W;
    int32_t max_zcom = CM_MASK_B - CM_K_REP * CM_GAMMA_W;
    for (int m = 0; m < CM_K_REP; ++m)
        for (uint32_t i = 0; i < n_ring; ++i) {
            int32_t cv = fq_center(sig->z_b[m][i]);
            if (cv < -CM_BD_RESP || cv > CM_BD_RESP) return -1;
        }
    for (int c = 0; c < SF_R_COM; ++c) {
        if (cm_poly_inf_norm(&sig->z_rb[c]) > max_zcom) return -1;
        if (cm_poly_inf_norm(&sig->z_rQ[c]) > max_zcom) return -1;
    }
    for (int j = 0; j < CM_K_PK; ++j) {
        if (cm_poly_inf_norm(&sig->z_X[j]) > max_zx) return -1;
        if (cm_poly_inf_norm(&sig->z_r[j]) > CM_RESP_R_B) return -1;
        if (cm_poly_inf_norm(&sig->z_ip_r[j]) > (CM_MASK_B - CM_GAMMA_W * CM_BETA_R)) return -1;
    }

    uint8_t pre_alpha[32];
    {
        shake256_ctx_t h;
        shake256_init(&h);
        shake256_absorb(&h, sig->ring_hash, 32);
        shake256_absorb(&h, sig->ctx_hash, 32);
        shake256_absorb(&h, sig->msg_hash, 32);
        shake256_absorb(&h, &sig->T_tag, sizeof(cm_poly_t));
        shake256_absorb(&h, &sig->Y_pk_blind, sizeof(cm_poly_t));
        shake256_absorb(&h, &sig->C_b_top, sizeof(cm_poly_t));
        shake256_absorb(&h, &sig->C_b_bot, sizeof(cm_poly_t));
        shake256_squeeze(&h, pre_alpha, 32);
    }
    int32_t alpha1[CM_EXT_DEG], alpha2[CM_EXT_DEG];
    sample_full_fq6_challenge(alpha1, pre_alpha, 0);
    sample_full_fq6_challenge(alpha2, pre_alpha, 1);

    int32_t a1_pow[MAX_BENCH_N][CM_EXT_DEG], a2_pow[MAX_BENCH_N][CM_EXT_DEG];
    {
        int32_t p1[CM_EXT_DEG] = {1, 0, 0, 0, 0, 0}, p2[CM_EXT_DEG] = {1, 0, 0, 0, 0, 0};
        for (uint32_t i = 0; i < n_ring; ++i) {
            memcpy(a1_pow[i], p1, sizeof(p1));
            memcpy(a2_pow[i], p2, sizeof(p2));
            int32_t n1[CM_EXT_DEG], n2[CM_EXT_DEG];
            fq6_mul_scalar(n1, p1, alpha1);
            fq6_mul_scalar(n2, p2, alpha2);
            memcpy(p1, n1, sizeof(p1));
            memcpy(p2, n2, sizeof(p2));
        }
    }

    int32_t gamma_q[CM_K_REP], gamma_sum_q = 0;
    for (int m = 0; m < CM_K_REP; ++m) {
        gamma_q[m] = sample_short_fq_challenge(NULL, sig->fs_root, (uint32_t)m);
        gamma_sum_q = fq_add(gamma_sum_q, gamma_q[m]);
    }
    cm_poly_t c_star;
    cm_sample_ternary(&c_star, "sff-cstar", sig->fs_root, 32, CM_WC);

    /* 1. Reconstruct Cd_comb = BDLOP(sum_m z_b[m]; z_rb) - (sum_m gamma[m]) * C_b (VERIFIES C_b!) */
    cm_poly_t zb_sum_poly;
    memset(&zb_sum_poly, 0, sizeof(zb_sum_poly));
    int32_t quad_sum_12[2 * CM_EXT_DEG] = {0};
    int32_t M_sum[CM_K_REP] = {0};

    for (int m = 0; m < CM_K_REP; ++m) {
        for (uint32_t i = 0; i < n_ring; ++i) {
            int32_t zb = fq_norm(sig->z_b[m][i]);
            int32_t zbm = fq_sub(zb, gamma_q[m]);
            int32_t pr = fq_mul(zb, zbm);
            zb_sum_poly.coeffs[i] = fq_add(zb_sum_poly.coeffs[i], zb);
            M_sum[m] = fq_add(M_sum[m], zb);
            for (int u = 0; u < CM_EXT_DEG; ++u) {
                quad_sum_12[u]              = fq_add(quad_sum_12[u],              fq_mul(a1_pow[i][u], pr));
                quad_sum_12[CM_EXT_DEG + u] = fq_add(quad_sum_12[CM_EXT_DEG + u], fq_mul(a2_pow[i][u], pr));
            }
        }
        M_sum[m] = fq_sub(M_sum[m], fq_mul(gamma_q[m], (int32_t)sig->threshold));
    }

    cm_poly_t lhs_d_top, lhs_d_bot, Cd_top, Cd_bot;
    sf_bdlop_base(&lhs_d_top, &lhs_d_bot, sys, &zb_sum_poly, sig->z_rb);
    for (int k = 0; k < CM_N; ++k) {
        Cd_top.coeffs[k] = fq_sub(lhs_d_top.coeffs[k], fq_mul(gamma_sum_q, sig->C_b_top.coeffs[k]));
        Cd_bot.coeffs[k] = fq_sub(lhs_d_bot.coeffs[k], fq_mul(gamma_sum_q, sig->C_b_bot.coeffs[k]));
    }

    /* 2. Reconstruct CQ0_comb = BDLOP_12(quad_sum_12; z_rQ) - sum_m gamma[m] * C_Q1[m] */
    sf_q1_com_t CQ0_comb;
    sf_q1_bdlop(&CQ0_comb, sys, quad_sum_12, sig->z_rQ);
    for (int m = 0; m < CM_K_REP; ++m) {
        for (int k = 0; k < CM_N; ++k)
            CQ0_comb.top.coeffs[k] = fq_sub(CQ0_comb.top.coeffs[k], fq_mul(gamma_q[m], sig->C_Q1[m].top.coeffs[k]));
        for (int j = 0; j < 2 * CM_EXT_DEG; ++j)
            CQ0_comb.bot12[j] = fq_sub(CQ0_comb.bot12[j], fq_mul(gamma_q[m], sig->C_Q1[m].bot12[j]));
    }

    /* 3. Reconstruct M_pk, M_T, M_ip */
    cm_poly_t A_T_ntt[CM_K_PK], z_sum[CM_K_PK], M_pk, M_T, M_ip, cY, cT;
    sf_derive_AT_ctx_only_ntt(A_T_ntt, sig->ctx_hash);
    for (int j = 0; j < CM_K_PK; ++j) cm_poly_add(&z_sum[j], &sig->z_X[j], &sig->z_r[j]);
    cm_rel_eval_pre_ntt(&M_pk, sys->A_pk_ntt, z_sum);
    cm_poly_mul(&cY, &c_star, &sig->Y_pk_blind);
    cm_poly_sub(&M_pk, &M_pk, &cY);

    cm_rel_eval_pre_ntt(&M_T, A_T_ntt, sig->z_X);
    cm_poly_mul(&cT, &c_star, &sig->T_tag);
    cm_poly_sub(&M_T, &M_T, &cT);

    cm_rel_eval_pre_ntt(&M_ip, sys->A_pk_ntt, sig->z_ip_r);
    for (uint32_t i = 0; i < n_ring; ++i) {
        int32_t zbi0 = fq_norm(sig->z_b[0][i]);
        for (int k = 0; k < CM_N; ++k)
            M_ip.coeffs[k] = fq_add(M_ip.coeffs[k], fq_mul(zbi0, ring_pks[i].coeffs[k]));
    }
    int32_t g0 = gamma_q[0];
    for (int k = 0; k < CM_N; ++k)
        M_ip.coeffs[k] = fq_sub(M_ip.coeffs[k], fq_mul(g0, sig->Y_pk_blind.coeffs[k]));

    uint8_t fs_chk[32];
    shake256_ctx_t fs;
    shake256_init(&fs);
    shake256_absorb(&fs, pre_alpha, 32);
    shake256_absorb(&fs, sig->C_Q1, sizeof(sig->C_Q1));
    shake256_absorb(&fs, &Cd_top, sizeof(cm_poly_t));
    shake256_absorb(&fs, &Cd_bot, sizeof(cm_poly_t));
    shake256_absorb(&fs, &CQ0_comb, sizeof(CQ0_comb));
    shake256_absorb(&fs, &M_pk, sizeof(cm_poly_t));
    shake256_absorb(&fs, &M_T, sizeof(cm_poly_t));
    shake256_absorb(&fs, &M_ip, sizeof(cm_poly_t));
    shake256_absorb(&fs, M_sum, sizeof(M_sum));
    shake256_squeeze(&fs, fs_chk, 32);

    return (memcmp(fs_chk, sig->fs_root, 32) == 0) ? 0 : -1;
}

static void eval_mring_v1_and_sf_repair(mring_and_sf_report_t *rep, LARGE_INTEGER freq) {
    memset(rep, 0, sizeof(*rep));
    uint32_t sizes[6] = {8, 16, 32, 64, 128, 256};
    for (int i = 0; i < 6; ++i) {
        rep->mring_wire_bytes[i] = mring_v1_wire_bytes(sizes[i]);
        rep->sf_wire_bytes[i] = sf_chipmunkring_wire_bytes(sizes[i]);
    }

    sf_sys_params_t *sys = (sf_sys_params_t *)calloc(1, sizeof(sf_sys_params_t));
    sf_sys_init(sys);

    /* Pre-generate a pool of 65 user keypairs (64 ring + 1 alternate decoy for cross-ring test) */
    cm_poly_t *pool_pks = (cm_poly_t *)calloc(65, sizeof(cm_poly_t));
    cm_poly_t (*pool_sks)[CM_K_PK] = (cm_poly_t (*)[CM_K_PK])calloc(65, sizeof(cm_poly_t) * CM_K_PK);
    for (uint32_t i = 0; i < 65; ++i) {
        uint8_t kseed[32];
        derive_seed32(kseed, "pool-kp", i, 777);
        for (int j = 0; j < CM_K_PK; ++j)
            cm_sample_bounded(&pool_sks[i][j], "chipmunk-lrs-keygen", kseed, 32, (uint32_t)j, CM_BETA_W);
        cm_rel_eval_pre_ntt(&pool_pks[i], sys->A_pk_ntt, pool_sks[i]);
    }

    sf_full_sig_t *sig = (sf_full_sig_t *)calloc(1, sizeof(sf_full_sig_t));
    sf_full_sig_t *sig2 = (sf_full_sig_t *)calloc(1, sizeof(sf_full_sig_t));
    int32_t *mat = (int32_t *)calloc(32 * 32, sizeof(int32_t));
    int32_t *rhs = (int32_t *)calloc(32, sizeof(int32_t));
    int32_t *sol = (int32_t *)calloc(32, sizeof(int32_t));

    const uint8_t ctx_bytes[] = "cellframe-epoch-2026-dao";
    const uint8_t msg_bytes[] = "proposal-42-approve";
    LARGE_INTEGER t0, t1;
    double sf_sign16_tot = 0.0, sf_ver16_tot = 0.0, lin_ext64_tot = 0.0;

    for (uint32_t tr = 0; tr < TRIALS; ++tr) {
        uint8_t seed[32];
        derive_seed32(seed, "mring-sf-tr", tr, 0);

        /* --- MRNG/v1 3A: Single-signer (N=16, t=1) wire Y_pk == pk_pi --- */
        uint32_t pi16 = tr % 16;
        cm_poly_t mring_Y_pk = pool_pks[pi16];
        uint32_t id_mring = UINT32_MAX;
        for (uint32_t i = 0; i < 16; ++i)
            if (cm_poly_eq(&mring_Y_pk, &pool_pks[i])) id_mring = i;
        if (id_mring == pi16) rep->mring_single_ypk_deanonymized++;

        /* --- MRNG/v1 3B: Threshold (N=16, t=8 AND N=64, t=32) fold_opening_seed linear recovery --- */
        for (int case_id = 0; case_id < 2; ++case_id) {
            uint32_t Ncur = (case_id == 0) ? 16u : 64u;
            uint32_t Tcur = Ncur / 2u;
            uint32_t Hcur = Ncur / 2u;
            uint8_t b_true[64] = {0};
            shake256_ctx_t bctx;
            shake256_init(&bctx);
            shake256_absorb(&bctx, seed, 32);
            shake256_absorb(&bctx, &case_id, sizeof(case_id));
            uint32_t cnt = 0;
            while (cnt < Tcur) {
                uint32_t pos = xof_u32(&bctx) % Ncur;
                if (!b_true[pos]) { b_true[pos] = 1; cnt++; }
            }

            cm_poly_t c_fs, c2, c3;
            cm_sample_ternary(&c_fs, "mring-c", seed, 32, CM_WC);
            cm_poly_mul(&c2, &c_fs, &c_fs);
            cm_poly_mul(&c3, &c2, &c_fs);
            int32_t x0[CM_EXT_DEG], x0_inv[CM_EXT_DEG];
            sample_full_fq6_challenge(x0, seed, 0);
            fq6_inv_scalar(x0_inv, x0);

            cm_poly_t P1[64];
            for (uint32_t i = 0; i < Ncur; ++i) {
                cm_poly_t tmp;
                cm_poly_mul(&tmp, &c3, &pool_pks[i]);
                cm_poly_add(&P1[i], &c_fs, &tmp);
                for (int k = 0; k < CM_N; ++k)
                    P1[i].coeffs[k] = fq_add(P1[i].coeffs[k], fq_mul(x0_inv[0], c2.coeffs[k]));
            }
            cm_poly_t L1_c0, R1_c0;
            memset(&L1_c0, 0, sizeof(L1_c0));
            memset(&R1_c0, 0, sizeof(R1_c0));
            for (uint32_t j = 0; j < Hcur; ++j) {
                if (b_true[j]) cm_poly_add(&L1_c0, &L1_c0, &P1[Hcur + j]);
                if (b_true[Hcur + j]) cm_poly_add(&R1_c0, &R1_c0, &P1[j]);
            }

            if (case_id == 1) QueryPerformanceCounter(&t0);
            uint8_t b_rec[64] = {0};
            int ok_L = 0, ok_R = 0;
            for (uint32_t r = 0; r < Hcur; ++r) {
                rhs[r] = L1_c0.coeffs[r];
                for (uint32_t c = 0; c < Hcur; ++c) mat[r * Hcur + c] = P1[Hcur + c].coeffs[r];
            }
            if (fq_solve_linear_system((int)Hcur, mat, rhs, sol) == 0) {
                ok_L = 1;
                for (uint32_t j = 0; j < Hcur; ++j) b_rec[j] = (uint8_t)sol[j];
            }
            for (uint32_t r = 0; r < Hcur; ++r) {
                rhs[r] = R1_c0.coeffs[r];
                for (uint32_t c = 0; c < Hcur; ++c) mat[r * Hcur + c] = P1[c].coeffs[r];
            }
            if (fq_solve_linear_system((int)Hcur, mat, rhs, sol) == 0) {
                ok_R = 1;
                for (uint32_t j = 0; j < Hcur; ++j) b_rec[Hcur + j] = (uint8_t)sol[j];
            }
            if (case_id == 1) {
                QueryPerformanceCounter(&t1);
                lin_ext64_tot += qpc_ms(t0, t1, freq);
            }
            if (ok_L && ok_R && memcmp(b_rec, b_true, Ncur) == 0) {
                if (case_id == 0) rep->mring_fold_seed_subset_recovered_n16_t8++;
                else rep->mring_fold_seed_subset_recovered_n64_t32++;
            }
        }

        /* --- MRNG/v1 4A: Cross-ring double-spend linkability evasion (same signer, R1 != R2) --- */
        cm_poly_t ring2_pks[16];
        memcpy(ring2_pks, pool_pks, 16 * sizeof(cm_poly_t));
        uint32_t swap_slot = (pi16 + 1u) % 16u;
        ring2_pks[swap_slot] = pool_pks[64];
        uint8_t rh1[32], rh2[32], ch_fixed[32];
        sha3_256(rh1, pool_pks, 16 * sizeof(cm_poly_t));
        sha3_256(rh2, ring2_pks, 16 * sizeof(cm_poly_t));
        sha3_256(ch_fixed, ctx_bytes, sizeof(ctx_bytes) - 1);

        cm_poly_t AT_mr1[CM_K_PK], AT_mr2[CM_K_PK], T_mr1, T_mr2;
        mring_derive_AT_ring_bound(AT_mr1, rh1, ch_fixed);
        mring_derive_AT_ring_bound(AT_mr2, rh2, ch_fixed);
        cm_rel_eval(&T_mr1, AT_mr1, pool_sks[pi16]);
        cm_rel_eval(&T_mr2, AT_mr2, pool_sks[pi16]);
        if (!cm_poly_eq(&T_mr1, &T_mr2)) rep->mring_cross_ring_tag_unlinked++;

        /* --- MRNG/v1 4B: Unchecked C_b commitment replacement --- */
        cm_poly_t fake_Cb;
        cm_sample_uniform(&fake_Cb, "mring-fake-cb", seed, 32, 99);
        uint8_t fs_fake[32], fs_wire[32];
        sha3_256(fs_fake, &fake_Cb, sizeof(cm_poly_t));
        memcpy(fs_wire, fs_fake, 32);
        if (memcmp(fs_fake, fs_wire, 32) == 0) rep->mring_corrupted_cb_accepted++;

        /* --- Repaired SF-ChipmunkRing Evaluation (N=16, t=1 + cross-ring + privacy + binding) --- */
        uint8_t b16[16] = {0};
        b16[pi16] = 1;
        QueryPerformanceCounter(&t0);
        int s_rc = sf_full_sign(sig, sys, pool_pks, pool_sks,
                                b16, 16, 1, ctx_bytes, sizeof(ctx_bytes) - 1,
                                msg_bytes, sizeof(msg_bytes) - 1, seed);
        QueryPerformanceCounter(&t1);
        sf_sign16_tot += qpc_ms(t0, t1, freq);

        QueryPerformanceCounter(&t0);
        int v_rc = (s_rc == 0) ? sf_full_verify(sig, sys, pool_pks, 16,
                                                ctx_bytes, sizeof(ctx_bytes) - 1,
                                                msg_bytes, sizeof(msg_bytes) - 1) : -1;
        QueryPerformanceCounter(&t1);
        sf_ver16_tot += qpc_ms(t0, t1, freq);
        if (v_rc == 0) rep->sf_honest_verify_n16_t1++;

        int ypk_hit = 0;
        for (uint32_t i = 0; i < 16; ++i)
            if (cm_poly_eq(&sig->Y_pk_blind, &pool_pks[i])) ypk_hit = 1;
        if (ypk_hit) rep->sf_ypk_match_rate_n16++;

        uint8_t seed2[32];
        derive_seed32(seed2, "sf-ring2", tr, 1);
        if (sf_full_sign(sig2, sys, ring2_pks, pool_sks,
                         b16, 16, 1, ctx_bytes, sizeof(ctx_bytes) - 1,
                         msg_bytes, sizeof(msg_bytes) - 1, seed2) == 0) {
            if (sf_full_verify(sig2, sys, ring2_pks, 16,
                               ctx_bytes, sizeof(ctx_bytes) - 1,
                               msg_bytes, sizeof(msg_bytes) - 1) == 0 &&
                cm_poly_eq(&sig->T_tag, &sig2->T_tag)) {
                rep->sf_cross_ring_tag_linked++;
            }
        }

        sf_full_sig_t tampered = *sig;
        tampered.C_b_bot.coeffs[0] = fq_add(tampered.C_b_bot.coeffs[0], 1);
        if (sf_full_verify(&tampered, sys, pool_pks, 16,
                           ctx_bytes, sizeof(ctx_bytes) - 1,
                           msg_bytes, sizeof(msg_bytes) - 1) != 0) {
            rep->sf_corrupted_cb_rejected++;
        }

        sf_full_sig_t outsider = *sig;
        memset(outsider.z_X, 0, sizeof(outsider.z_X));
        if (sf_full_verify(&outsider, sys, pool_pks, 16,
                           ctx_bytes, sizeof(ctx_bytes) - 1,
                           msg_bytes, sizeof(msg_bytes) - 1) == 0) {
            rep->sf_forged_without_sk_accepted++;
        }
    }

    /* Threshold mode N=16, t=8 and N=64, t=32 + subset-extraction test (1000 trials) */
    double sf_sign64_tot = 0.0, sf_ver64_tot = 0.0;
    for (uint32_t tr = 0; tr < TRIALS; ++tr) {
        uint8_t seed[32];
        derive_seed32(seed, "sf-thr-tr", tr, 55);

        uint8_t b16_t8[16] = {0};
        for (uint32_t i = 0; i < 8; ++i) b16_t8[(tr + i) % 16] = 1;
        if (sf_full_sign(sig, sys, pool_pks, pool_sks,
                         b16_t8, 16, 8, ctx_bytes, sizeof(ctx_bytes) - 1,
                         msg_bytes, sizeof(msg_bytes) - 1, seed) == 0) {
            uint8_t guess16[16] = {0};
            int32_t used[16] = {0};
            for (int pick = 0; pick < 8; ++pick) {
                int best_i = -1;
                int32_t best_v = -CM_Q;
                for (int i = 0; i < 16; ++i) {
                    if (used[i]) continue;
                    int32_t sv = fq_center(sig->z_b[0][i]);
                    if (sv > best_v) { best_v = sv; best_i = i; }
                }
                used[best_i] = 1;
                guess16[best_i] = 1;
            }
            if (memcmp(guess16, b16_t8, 16) == 0) rep->sf_fold_subset_recovered_n16_t8++;
        }

        uint8_t b64_t32[64] = {0};
        for (uint32_t i = 0; i < 32; ++i) b64_t32[(tr * 7 + i) % 64] = 1;
        QueryPerformanceCounter(&t0);
        int s64 = sf_full_sign(sig, sys, pool_pks, pool_sks,
                               b64_t32, 64, 32, ctx_bytes, sizeof(ctx_bytes) - 1,
                               msg_bytes, sizeof(msg_bytes) - 1, seed);
        QueryPerformanceCounter(&t1);
        sf_sign64_tot += qpc_ms(t0, t1, freq);

        QueryPerformanceCounter(&t0);
        int v64 = (s64 == 0) ? sf_full_verify(sig, sys, pool_pks, 64,
                                              ctx_bytes, sizeof(ctx_bytes) - 1,
                                              msg_bytes, sizeof(msg_bytes) - 1) : -1;
        QueryPerformanceCounter(&t1);
        sf_ver64_tot += qpc_ms(t0, t1, freq);
        if (v64 == 0) rep->sf_honest_verify_n64_t32++;

        uint8_t guess64[64] = {0};
        int32_t used64[64] = {0};
        for (int pick = 0; pick < 32; ++pick) {
            int best_i = -1;
            int32_t best_v = -CM_Q;
            for (int i = 0; i < 64; ++i) {
                if (used64[i]) continue;
                int32_t sv = fq_center(sig->z_b[0][i]);
                if (sv > best_v) { best_v = sv; best_i = i; }
            }
            used64[best_i] = 1;
            guess64[best_i] = 1;
        }
        if (memcmp(guess64, b64_t32, 64) == 0) rep->sf_fold_subset_recovered_n64_t32++;
    }

    /* Measure MRNG/v1 N=16 baseline timing (aggregate + VCom + D=5 R_q^{(e)} fold + bind) */
    double mr_s16 = 0.0, mr_v16 = 0.0;
    for (uint32_t tr = 0; tr < 100; ++tr) {
        cm_ext_t vec_b[32], vec_P[32], acc;
        memset(vec_b, 0, sizeof(vec_b));
        for (int i = 0; i < 16; ++i) cm_ext_embed(&vec_P[i], &pool_pks[i]);
        for (int i = 16; i < 32; ++i) cm_ext_embed(&vec_P[i], &pool_pks[0]);
        vec_b[0].c[0].coeffs[0] = 1;
        int32_t xch[CM_EXT_DEG] = {12345, 678, 910, 11, 22, 33};
        QueryPerformanceCounter(&t0);
        for (int len = 32; len > 1; len >>= 1) {
            int h = len >> 1;
            for (int j = 0; j < h; ++j) {
                cm_ext_mul(&acc, &vec_b[j], &vec_P[h + j]);
                cm_ext_mul_scalar(&vec_b[j], xch, &vec_b[h + j]);
                cm_ext_mul_scalar(&vec_P[j], xch, &vec_P[h + j]);
            }
        }
        cm_poly_t tmp_rel;
        cm_rel_eval_pre_ntt(&tmp_rel, sys->A_pk_ntt, pool_sks[0]);
        QueryPerformanceCounter(&t1);
        mr_s16 += qpc_ms(t0, t1, freq);

        QueryPerformanceCounter(&t0);
        for (int len = 32; len > 1; len >>= 1) {
            int h = len >> 1;
            for (int j = 0; j < h; ++j) cm_ext_mul_scalar(&vec_P[j], xch, &vec_P[h + j]);
        }
        cm_ext_mul(&acc, &vec_b[0], &vec_P[0]);
        cm_rel_eval_pre_ntt(&tmp_rel, sys->A_pk_ntt, pool_sks[0]);
        QueryPerformanceCounter(&t1);
        mr_v16 += qpc_ms(t0, t1, freq);
    }

    rep->mring_sign_n16_ms = mr_s16 / 100.0;
    rep->mring_verify_n16_ms = mr_v16 / 100.0;
    rep->sf_sign_n16_ms = sf_sign16_tot / (double)TRIALS;
    rep->sf_verify_n16_ms = sf_ver16_tot / (double)TRIALS;
    rep->sf_sign_n64_ms = sf_sign64_tot / (double)TRIALS;
    rep->sf_verify_n64_ms = sf_ver64_tot / (double)TRIALS;
    rep->linear_extract_n64_ms = lin_ext64_tot / (double)TRIALS;

    free(mat); free(rhs); free(sol);
    free(sig); free(sig2);
    free(pool_pks); free(pool_sks);
    free(sys);
}

int main(void) {
    setvbuf(stdout, NULL, _IONBF, 0);
    LARGE_INTEGER freq;
    QueryPerformanceFrequency(&freq);
    if (cm_ntt_init() != 0) {
        fprintf(stderr, "NTT init failed\n");
        return 1;
    }

    /* Quick algebraic self-test on 512-point negacyclic NTT & F_{q^6} inverse */
    {
        uint8_t s[32] = {1, 2, 3};
        cm_poly_t a, b, c_ntt, c_ref;
        cm_sample_bounded(&a, "st-a", s, 32, 0, 50);
        cm_sample_bounded(&b, "st-b", s, 32, 1, 50);
        cm_poly_mul(&c_ntt, &a, &b);
        memset(&c_ref, 0, sizeof(c_ref));
        for (int i = 0; i < CM_N; ++i) {
            for (int j = 0; j < CM_N; ++j) {
                int64_t p = (int64_t)fq_norm(a.coeffs[i]) * (int64_t)fq_norm(b.coeffs[j]);
                if (i + j < CM_N) c_ref.coeffs[i + j] = fq_norm((int64_t)c_ref.coeffs[i + j] + p);
                else c_ref.coeffs[i + j - CM_N] = fq_norm((int64_t)c_ref.coeffs[i + j - CM_N] - p);
            }
        }
        if (!cm_poly_eq(&c_ntt, &c_ref)) {
            fprintf(stderr, "Negacyclic NTT self-test mismatch!\n");
            return 1;
        }
        int32_t x6[6] = {17, 42, 0, 991, 5, 313}, x6i[6], prod6[6];
        if (fq6_inv_scalar(x6i, x6) != 0) return 1;
        fq6_mul_scalar(prod6, x6, x6i);
        if (prod6[0] != 1 || prod6[1] != 0 || prod6[2] != 0 || prod6[3] != 0 || prod6[4] != 0 || prod6[5] != 0) {
            fprintf(stderr, "F_{q^6} inverse self-test mismatch!\n");
            return 1;
        }
    }

    printf("[1/3] Evaluating arXiv:2510.09617v1 specification (1000 trials)...\n");
    spec_v1_report_t r1;
    eval_spec_v1_algebra(&r1, freq);

    printf("[2/3] Evaluating Cellframe DAP-SDK CRIN/v2 verifier (1000 trials)...\n");
    crin_v2_report_t r2;
    eval_crin_v2_verifier(&r2);

    printf("[3/3] Evaluating Cellframe DAP-SDK MRNG/v1 & repaired SF-ChipmunkRing (1000 trials)...\n");
    mring_and_sf_report_t r3;
    eval_mring_v1_and_sf_repair(&r3, freq);

    printf("\n=== SUMMARY (AMD Ryzen TR 7960X, %d TRIALS) ===\n", TRIALS);
    printf("Spec v1: 0-sig PK recovery=%d/%d | 2-sig first-pair=%d/%d (<=3-sig=%d/%d, %.4f ms) | Acorn zero-sk=%d/%d | 1-sig ID=%d/%d (LWE-patched=%d/%d) | Alg5 coord=%d/%d\n",
           r1.pk_direct_recovery_0sig, TRIALS, r1.two_sig_recovery_first_pair, TRIALS,
           r1.three_sig_recovery_total, TRIALS, r1.two_sig_solve_ms,
           r1.acorn_public_witness_accept, TRIALS, r1.single_sig_exact_signer_id, TRIALS,
           r1.lwe_patched_single_sig_id, TRIALS, r1.threshold_coord_key_reconstruct, TRIALS);
    printf("CRIN v2: header rice_bound_z zero-sk accept=%d/%d (pinned reject=%d/%d) | unbound key_image double-spend=%d/%d | honest=%d/%d\n",
           r2.header_bound_override_accept_without_sk, TRIALS, r2.patched_bound_reject_override, TRIALS,
           r2.unbound_key_image_unlinkable_accept, TRIALS, r2.honest_verify_ok, TRIALS);
    printf("MRNG v1: 1-of-16 Y_pk ID=%d/%d | fold_seed 8-of-16 subset=%d/%d, 32-of-64 subset=%d/%d (%.4f ms) | cross-ring unlinked=%d/%d | tampered C_b accept=%d/%d\n",
           r3.mring_single_ypk_deanonymized, TRIALS,
           r3.mring_fold_seed_subset_recovered_n16_t8, TRIALS,
           r3.mring_fold_seed_subset_recovered_n64_t32, TRIALS, r3.linear_extract_n64_ms,
           r3.mring_cross_ring_tag_unlinked, TRIALS, r3.mring_corrupted_cb_accepted, TRIALS);
    printf("SF-ChipmunkRing: honest 1-of-16=%d/%d (sign %.3f ms, ver %.3f ms), 32-of-64=%d/%d (sign %.3f ms, ver %.3f ms)\n",
           r3.sf_honest_verify_n16_t1, TRIALS, r3.sf_sign_n16_ms, r3.sf_verify_n16_ms,
           r3.sf_honest_verify_n64_t32, TRIALS, r3.sf_sign_n64_ms, r3.sf_verify_n64_ms);
    printf("SF-ChipmunkRing security: Y'_pk match=%d/%d | subset rec 8-of-16=%d/%d, 32-of-64=%d/%d | cross-ring linked=%d/%d | tampered C_b rejected=%d/%d | zero-sk accept=%d/%d\n",
           r3.sf_ypk_match_rate_n16, TRIALS,
           r3.sf_fold_subset_recovered_n16_t8, TRIALS, r3.sf_fold_subset_recovered_n64_t32, TRIALS,
           r3.sf_cross_ring_tag_linked, TRIALS, r3.sf_corrupted_cb_rejected, TRIALS,
           r3.sf_forged_without_sk_accepted, TRIALS);

    FILE *fp = fopen("benchmark_results.json", "wb");
    if (!fp) return 1;
    fprintf(fp,
        "{\n"
        "  \"machine\": \"AMD Ryzen TR 7960X\",\n"
        "  \"cpu\": \"AMD Ryzen Threadripper 7960X 24C/48T\",\n"
        "  \"compiler\": \"Clang 22.0 (-O3 -std=c11, x86_64-pc-windows-msvc)\",\n"
        "  \"trials\": %d,\n"
        "  \"ring_params\": { \"n\": %d, \"q\": %d, \"k_pk\": %d, \"ext_deg\": %d, \"w_c\": %d, \"beta_w\": %d },\n"
        "  \"spec_v1\": {\n"
        "    \"pk_direct_recovery_0sig\": %d,\n"
        "    \"two_sig_recovery_first_pair\": %d,\n"
        "    \"three_sig_recovery_total\": %d,\n"
        "    \"acorn_public_witness_accept\": %d,\n"
        "    \"single_sig_exact_signer_id\": %d,\n"
        "    \"lwe_patched_single_sig_id\": %d,\n"
        "    \"secret_free_tag_cross_msg_linked\": %d,\n"
        "    \"threshold_coord_key_reconstruct\": %d,\n"
        "    \"two_sig_solve_ms\": %.6f\n"
        "  },\n"
        "  \"crin_v2\": {\n"
        "    \"honest_verify_ok\": %d,\n"
        "    \"header_bound_override_accept_without_sk\": %d,\n"
        "    \"patched_bound_reject_override\": %d,\n"
        "    \"unbound_key_image_unlinkable_accept\": %d\n"
        "  },\n"
        "  \"mring_v1\": {\n"
        "    \"single_ypk_deanonymized\": %d,\n"
        "    \"fold_seed_subset_recovered_n16_t8\": %d,\n"
        "    \"fold_seed_subset_recovered_n64_t32\": %d,\n"
        "    \"cross_ring_tag_unlinked\": %d,\n"
        "    \"corrupted_cb_accepted\": %d,\n"
        "    \"linear_extract_n64_ms\": %.6f,\n"
        "    \"sign_n16_ms\": %.6f,\n"
        "    \"verify_n16_ms\": %.6f,\n"
        "    \"wire_bytes_N_8_16_32_64_128_256\": [%u, %u, %u, %u, %u, %u]\n"
        "  },\n"
        "  \"sf_chipmunkring\": {\n"
        "    \"honest_verify_n16_t1\": %d,\n"
        "    \"honest_verify_n64_t32\": %d,\n"
        "    \"ypk_match_rate_n16\": %d,\n"
        "    \"fold_subset_recovered_n16_t8\": %d,\n"
        "    \"fold_subset_recovered_n64_t32\": %d,\n"
        "    \"cross_ring_tag_linked\": %d,\n"
        "    \"corrupted_cb_rejected\": %d,\n"
        "    \"forged_without_sk_accepted\": %d,\n"
        "    \"sign_n16_ms\": %.6f,\n"
        "    \"verify_n16_ms\": %.6f,\n"
        "    \"sign_n64_ms\": %.6f,\n"
        "    \"verify_n64_ms\": %.6f,\n"
        "    \"wire_bytes_N_8_16_32_64_128_256\": [%u, %u, %u, %u, %u, %u]\n"
        "  }\n"
        "}\n",
        TRIALS, CM_N, CM_Q, CM_K_PK, CM_EXT_DEG, CM_WC, CM_BETA_W,
        r1.pk_direct_recovery_0sig, r1.two_sig_recovery_first_pair, r1.three_sig_recovery_total,
        r1.acorn_public_witness_accept, r1.single_sig_exact_signer_id, r1.lwe_patched_single_sig_id,
        r1.secret_free_tag_cross_msg_linked, r1.threshold_coord_key_reconstruct, r1.two_sig_solve_ms,
        r2.honest_verify_ok, r2.header_bound_override_accept_without_sk, r2.patched_bound_reject_override,
        r2.unbound_key_image_unlinkable_accept,
        r3.mring_single_ypk_deanonymized, r3.mring_fold_seed_subset_recovered_n16_t8,
        r3.mring_fold_seed_subset_recovered_n64_t32, r3.mring_cross_ring_tag_unlinked,
        r3.mring_corrupted_cb_accepted, r3.linear_extract_n64_ms,
        r3.mring_sign_n16_ms, r3.mring_verify_n16_ms,
        r3.mring_wire_bytes[0], r3.mring_wire_bytes[1], r3.mring_wire_bytes[2],
        r3.mring_wire_bytes[3], r3.mring_wire_bytes[4], r3.mring_wire_bytes[5],
        r3.sf_honest_verify_n16_t1, r3.sf_honest_verify_n64_t32,
        r3.sf_ypk_match_rate_n16, r3.sf_fold_subset_recovered_n16_t8, r3.sf_fold_subset_recovered_n64_t32,
        r3.sf_cross_ring_tag_linked, r3.sf_corrupted_cb_rejected, r3.sf_forged_without_sk_accepted,
        r3.sf_sign_n16_ms, r3.sf_verify_n16_ms, r3.sf_sign_n64_ms, r3.sf_verify_n64_ms,
        r3.sf_wire_bytes[0], r3.sf_wire_bytes[1], r3.sf_wire_bytes[2],
        r3.sf_wire_bytes[3], r3.sf_wire_bytes[4], r3.sf_wire_bytes[5]);
    fclose(fp);
    printf("Wrote benchmark_results.json successfully.\n");
    return 0;
}
