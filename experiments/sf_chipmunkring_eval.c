/*
 * sf_chipmunkring_eval.c
 * Local dependency-free C11 algebraic evaluation and benchmark suite for:
 *   1. arXiv:2510.09617v1 ChipmunkRing specification (GAMMA=6 HOTS + AcornProof + Alg. 5 Shamir);
 *   2. Cellframe dap-sdk CRIN/v2 verifier model (chipmunk_ring.c Rice header bound & key_image check,
 *      evaluated at d=128, k=2, l=2, eta=1, phi=88 with modulus q=3168257);
 *   3. Cellframe dap-sdk MRNG/v1 full protocol reimplementation (chipmunk_mring.c /
 *      chipmunk_mring_fold.c / chipmunk_mring_statement.c: wire Y_pk, fold_opening_seed,
 *      ring-bound A_T, and C_b commitment handling);
 *   4. Candidate repair SF-ChipmunkRing (drop-in 1-row top-commitment profile: blinded Y'_pk,
 *      context-only A_T, and dual-challenge mask-first BDLOP binary/threshold proofs).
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
 * 1. Published Specification Evaluation (arXiv:2510.09617v1 + GAMMA=6 HOTS)
 * ========================================================================= */
#define HOTS_GAMMA       6
#define HOTS_PHI         13
#define HOTS_ALPHA_H     37
#define HOTS_PHI_ALPHA   (HOTS_PHI * HOTS_ALPHA_H) /* 481 */
#define HOTS_SIG_BOUND   (2 * HOTS_PHI_ALPHA)      /* 962 */
#define SPEC_RING_N      16

typedef struct {
    int honest_verify_ok;
    int pk_direct_recovery_0sig_gamma6;
    int two_sig_recovery_with_crd3_counter;
    int two_sig_recovery_if_leaf_reused_first_pair;
    int three_sig_recovery_if_leaf_reused;
    int acorn_alg4_public_only_accept;
    int full_alg3_zero_sk_forgery_accept;
    int single_sig_hots_signer_id;
    int secret_free_tag_cross_msg_linked;
    int alg5_coordinator_shamir_reconstruct;
    double two_sig_solve_gamma6_ms;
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
    /* Eq. (5) / Section 3.3 specifies iterated SHAKE256 (100 iterations in fast mode). */
    for (int it = 0; it < 100; ++it) {
        uint8_t nxt[96];
        shake256_init(&ctx);
        shake256_absorb(&ctx, cur, 96);
        shake256_squeeze(&ctx, nxt, 96);
        memcpy(cur, nxt, 96);
    }
    memcpy(out, cur, 96);
}

static int hots_verify_member(const cm_poly_t A_ntt[HOTS_GAMMA],
                              const cm_poly_t *v0, const cm_poly_t *v1,
                              const cm_poly_t sig[HOTS_GAMMA],
                              const cm_poly_t *hc) {
    for (int j = 0; j < HOTS_GAMMA; ++j) {
        if (cm_poly_inf_norm(&sig[j]) > HOTS_SIG_BOUND) return -1;
    }
    cm_poly_t lhs, rhs0, rhs;
    cm_rel_eval_pre_ntt(&lhs, A_ntt, sig);
    cm_poly_mul(&rhs0, v0, hc);
    cm_poly_add(&rhs, &rhs0, v1);
    return cm_poly_eq(&lhs, &rhs) ? 0 : -1;
}

static int spec_alg3_verify(const cm_poly_t A_ntt[HOTS_GAMMA],
                            const cm_poly_t ring_v0[SPEC_RING_N],
                            const cm_poly_t ring_v1[SPEC_RING_N],
                            const uint8_t pk_digests[SPEC_RING_N][32],
                            const uint8_t ring_hash[32],
                            const uint8_t *msg, size_t mlen,
                            const uint8_t r_pub[SPEC_RING_N][32],
                            const uint8_t acorn_proofs[SPEC_RING_N][96],
                            const cm_poly_t sig_chip[HOTS_GAMMA]) {
    /* Algorithm 3 step 1: run Algorithm 4 (VerifyAcorn) on all N members */
    for (uint32_t i = 0; i < SPEC_RING_N; ++i) {
        uint8_t chk[96];
        acorn_iter_hash(chk, pk_digests[i], msg, mlen, r_pub[i]);
        if (memcmp(chk, acorn_proofs[i], 96) != 0) return -1;
    }
    /* Algorithm 3 step 2: recompute challenge c = SHA3-256(M || ring_hash || acorn_proofs) */
    uint8_t c_bytes[32];
    {
        shake256_ctx_t h;
        shake256_init(&h);
        shake256_absorb(&h, msg, mlen);
        shake256_absorb(&h, ring_hash, 32);
        shake256_absorb(&h, acorn_proofs, sizeof(uint8_t) * SPEC_RING_N * 96);
        shake256_finalize(&h, 0x06);
        memcpy(c_bytes, h.st, 32);
    }
    cm_poly_t hc;
    cm_sample_ternary(&hc, "hots-H-c", c_bytes, 32, HOTS_ALPHA_H);

    /* Algorithm 3 line 245: verify core Chipmunk HOTS signature on c against the ring */
    for (uint32_t i = 0; i < SPEC_RING_N; ++i) {
        if (hots_verify_member(A_ntt, &ring_v0[i], &ring_v1[i], sig_chip, &hc) == 0)
            return 0;
    }
    return -1;
}

static void eval_spec_v1_algebra(spec_v1_report_t *rep, LARGE_INTEGER freq) {
    memset(rep, 0, sizeof(*rep));
    LARGE_INTEGER t0, t1;
    double total_solve_ms = 0.0;
    uint32_t solved_count = 0;

    /* Shared GAMMA=6 HOTS matrix A in R_q^{1 x 6} (chipmunk_hots.c lines 90-130) */
    cm_poly_t A[HOTS_GAMMA], A_ntt[HOTS_GAMMA];
    {
        uint8_t sys_seed[32] = {0x78, 0x56, 0x34, 0x12};
        for (int j = 0; j < HOTS_GAMMA; ++j) {
            cm_sample_uniform(&A[j], "hots-matrix-a-v2", sys_seed, 32, (uint32_t)j);
            A_ntt[j] = A[j];
            cm_poly_ntt(&A_ntt[j]);
        }
    }

    cm_poly_t *ring_v0 = (cm_poly_t *)calloc(SPEC_RING_N, sizeof(cm_poly_t));
    cm_poly_t *ring_v1 = (cm_poly_t *)calloc(SPEC_RING_N, sizeof(cm_poly_t));

    for (uint32_t tr = 0; tr < TRIALS; ++tr) {
        uint8_t seed[32];
        derive_seed32(seed, "spec-v1-gamma6", tr, 0);

        uint32_t pi_idx = tr % SPEC_RING_N;
        cm_poly_t pi_s0[HOTS_GAMMA], pi_s1[HOTS_GAMMA];
        uint8_t pk_dig[SPEC_RING_N][32];

        for (uint32_t i = 0; i < SPEC_RING_N; ++i) {
            uint8_t mseed[32];
            derive_seed32(mseed, "spec-member", tr, i);
            cm_poly_t ms0[HOTS_GAMMA], ms1[HOTS_GAMMA];
            for (int j = 0; j < HOTS_GAMMA; ++j) {
                cm_sample_bounded(&ms0[j], "hots-s0", mseed, 32, (uint32_t)j, HOTS_PHI);
                cm_sample_bounded(&ms1[j], "hots-s1", mseed, 32, (uint32_t)(HOTS_GAMMA + j), HOTS_PHI_ALPHA);
                if (i == pi_idx) {
                    pi_s0[j] = ms0[j];
                    pi_s1[j] = ms1[j];
                }
            }
            cm_rel_eval_pre_ntt(&ring_v0[i], A_ntt, ms0);
            cm_rel_eval_pre_ntt(&ring_v1[i], A_ntt, ms1);

            shake256_ctx_t dctx;
            shake256_init(&dctx);
            shake256_absorb(&dctx, &ring_v0[i], sizeof(cm_poly_t));
            shake256_absorb(&dctx, &ring_v1[i], sizeof(cm_poly_t));
            shake256_finalize(&dctx, 0x06);
            memcpy(pk_dig[i], dctx.st, 32);
        }

        uint8_t ring_hash[32];
        sha3_256(ring_hash, pk_dig, sizeof(pk_dig));

        /* 1a. Check 0-signature direct inversion on GAMMA=6 Module-SIS key (underdetermined 6 -> 1) */
        {
            cm_poly_t a0_inv;
            if (cm_poly_inv(&a0_inv, &A[0]) == 0) {
                cm_poly_t cand_s0[HOTS_GAMMA], cand_s1[HOTS_GAMMA];
                memset(cand_s0, 0, sizeof(cand_s0));
                memset(cand_s1, 0, sizeof(cand_s1));
                cm_poly_mul(&cand_s0[0], &a0_inv, &ring_v0[pi_idx]);
                cm_poly_mul(&cand_s1[0], &a0_inv, &ring_v1[pi_idx]);
                int exact_match = 1;
                for (int j = 0; j < HOTS_GAMMA; ++j) {
                    if (!cm_poly_eq(&cand_s0[j], &pi_s0[j]) || !cm_poly_eq(&cand_s1[j], &pi_s1[j]))
                        exact_match = 0;
                }
                int short_preimage = (cm_poly_inf_norm(&cand_s0[0]) <= HOTS_PHI &&
                                      cm_poly_inf_norm(&cand_s1[0]) <= HOTS_PHI_ALPHA);
                if (exact_match || short_preimage)
                    rep->pk_direct_recovery_0sig_gamma6++;
            }
        }

        /* Honest Algorithm 2 signature on msg1 by signer pi_idx */
        const uint8_t msg1[] = "cellframe-tx-1";
        const uint8_t msg2[] = "cellframe-tx-2";
        uint8_t r_pub[SPEC_RING_N][32], acorn_proofs[SPEC_RING_N][96];
        for (uint32_t i = 0; i < SPEC_RING_N; ++i) {
            derive_seed32(r_pub[i], "acorn-r1", tr, i);
            acorn_iter_hash(acorn_proofs[i], pk_dig[i], msg1, sizeof(msg1) - 1, r_pub[i]);
        }
        uint8_t c1_bytes[32];
        {
            shake256_ctx_t h;
            shake256_init(&h);
            shake256_absorb(&h, msg1, sizeof(msg1) - 1);
            shake256_absorb(&h, ring_hash, 32);
            shake256_absorb(&h, acorn_proofs, sizeof(acorn_proofs));
            shake256_finalize(&h, 0x06);
            memcpy(c1_bytes, h.st, 32);
        }
        cm_poly_t hc1, sig1[HOTS_GAMMA];
        cm_sample_ternary(&hc1, "hots-H-c", c1_bytes, 32, HOTS_ALPHA_H);
        for (int j = 0; j < HOTS_GAMMA; ++j) {
            cm_poly_t prod;
            cm_poly_mul(&prod, &pi_s0[j], &hc1);
            cm_poly_add(&sig1[j], &prod, &pi_s1[j]);
        }

        if (spec_alg3_verify(A_ntt, ring_v0, ring_v1, pk_dig, ring_hash,
                             msg1, sizeof(msg1) - 1, r_pub, acorn_proofs, sig1) == 0) {
            rep->honest_verify_ok++;
        }

        /* 1-signature signer identification via Algorithm 3's unmasked HOTS verification */
        uint32_t found_signer = UINT32_MAX, match_cnt = 0;
        for (uint32_t i = 0; i < SPEC_RING_N; ++i) {
            if (hots_verify_member(A_ntt, &ring_v0[i], &ring_v1[i], sig1, &hc1) == 0) {
                found_signer = i;
                match_cnt++;
            }
        }
        if (match_cnt == 1 && found_signer == pi_idx)
            rep->single_sig_hots_signer_id++;

        /* 1b. CR-D3 one-time leaf counter vs. leaf reuse across >= 2 messages */
        uint32_t leaf_sigs_issued = 1u;
        if (leaf_sigs_issued < 1u) {
            /* CR-D3 (CHIPMUNK_MAX_SIGNATURES = 1u in chipmunk.h) refuses a second signature */
            rep->two_sig_recovery_with_crd3_counter++;
        }
        {
            /* Hypothetical leaf reuse under multi-query EUF-CMA without stateful leaf rotation */
            cm_poly_t hc_m[3], sig_m[3][HOTS_GAMMA];
            hc_m[0] = hc1;
            for (int j = 0; j < HOTS_GAMMA; ++j) sig_m[0][j] = sig1[j];
            for (uint32_t m = 1; m < 3; ++m) {
                uint8_t cm_seed[32];
                derive_seed32(cm_seed, "hots-reuse-msg", tr, m);
                cm_sample_ternary(&hc_m[m], "hots-H-c", cm_seed, 32, HOTS_ALPHA_H);
                for (int j = 0; j < HOTS_GAMMA; ++j) {
                    cm_poly_t prod;
                    cm_poly_mul(&prod, &pi_s0[j], &hc_m[m]);
                    cm_poly_add(&sig_m[m][j], &prod, &pi_s1[j]);
                }
            }
            QueryPerformanceCounter(&t0);
            cm_poly_t dh, dh_inv;
            cm_poly_sub(&dh, &hc_m[0], &hc_m[1]);
            int pair_idx = -1;
            if (cm_poly_inv(&dh_inv, &dh) == 0) {
                pair_idx = 1;
            } else {
                cm_poly_sub(&dh, &hc_m[0], &hc_m[2]);
                if (cm_poly_inv(&dh_inv, &dh) == 0) pair_idx = 2;
            }
            int all_ok = (pair_idx > 0);
            if (pair_idx > 0) {
                for (int j = 0; j < HOTS_GAMMA; ++j) {
                    cm_poly_t dsig, rec_s0, rec_s1, tmp;
                    cm_poly_sub(&dsig, &sig_m[0][j], &sig_m[pair_idx][j]);
                    cm_poly_mul(&rec_s0, &dsig, &dh_inv);
                    cm_poly_mul(&tmp, &rec_s0, &hc_m[0]);
                    cm_poly_sub(&rec_s1, &sig_m[0][j], &tmp);
                    if (!cm_poly_eq(&rec_s0, &pi_s0[j]) || !cm_poly_eq(&rec_s1, &pi_s1[j]))
                        all_ok = 0;
                }
            }
            QueryPerformanceCounter(&t1);
            if (all_ok) {
                if (pair_idx == 1) rep->two_sig_recovery_if_leaf_reused_first_pair++;
                rep->three_sig_recovery_if_leaf_reused++;
                total_solve_ms += qpc_ms(t0, t1, freq);
                solved_count++;
            }
        }

        /* 1c. Public-only AcornProof (Algorithm 4) vs. full Algorithm 3 zero-key forgery */
        {
            const uint8_t forge_msg[] = "outsider-forged-tx";
            uint8_t r_forged[SPEC_RING_N][32], acorn_forged[SPEC_RING_N][96];
            for (uint32_t i = 0; i < SPEC_RING_N; ++i) {
                derive_seed32(r_forged[i], "outsider-r", tr, i);
                acorn_iter_hash(acorn_forged[i], pk_dig[i], forge_msg, sizeof(forge_msg) - 1, r_forged[i]);
            }
            int alg4_all_ok = 1;
            for (uint32_t i = 0; i < SPEC_RING_N; ++i) {
                uint8_t chk[96];
                acorn_iter_hash(chk, pk_dig[i], forge_msg, sizeof(forge_msg) - 1, r_forged[i]);
                if (memcmp(chk, acorn_forged[i], 96) != 0) alg4_all_ok = 0;
            }
            if (alg4_all_ok) rep->acorn_alg4_public_only_accept++;

            /* Zero-key outsider supplies bounded dummy HOTS polynomials to full Algorithm 3 */
            cm_poly_t dummy_hots[HOTS_GAMMA];
            for (int j = 0; j < HOTS_GAMMA; ++j)
                cm_sample_bounded(&dummy_hots[j], "outsider-hots", seed, 32, (uint32_t)j, HOTS_PHI_ALPHA);
            if (spec_alg3_verify(A_ntt, ring_v0, ring_v1, pk_dig, ring_hash,
                                 forge_msg, sizeof(forge_msg) - 1,
                                 r_forged, acorn_forged, dummy_hots) == 0) {
                rep->full_alg3_zero_sk_forgery_accept++;
            }
        }

        /* Secret-free link tag I = SHA3-256(ring_hash || M || c) across two messages by same signer */
        {
            uint8_t r_pub2[SPEC_RING_N][32], acorn_proofs2[SPEC_RING_N][96], c2_bytes[32];
            for (uint32_t i = 0; i < SPEC_RING_N; ++i) {
                derive_seed32(r_pub2[i], "acorn-r2", tr, i);
                acorn_iter_hash(acorn_proofs2[i], pk_dig[i], msg2, sizeof(msg2) - 1, r_pub2[i]);
            }
            shake256_ctx_t h;
            shake256_init(&h);
            shake256_absorb(&h, msg2, sizeof(msg2) - 1);
            shake256_absorb(&h, ring_hash, 32);
            shake256_absorb(&h, acorn_proofs2, sizeof(acorn_proofs2));
            shake256_finalize(&h, 0x06);
            memcpy(c2_bytes, h.st, 32);

            uint8_t tag1[32], tag2[32], buf1[78], buf2[78];
            memcpy(buf1, ring_hash, 32); memcpy(buf1 + 32, msg1, 14); memcpy(buf1 + 46, c1_bytes, 32);
            memcpy(buf2, ring_hash, 32); memcpy(buf2 + 32, msg2, 14); memcpy(buf2 + 46, c2_bytes, 32);
            sha3_256(tag1, buf1, 78);
            sha3_256(tag2, buf2, 78);
            if (memcmp(tag1, tag2, 32) == 0) rep->secret_free_tag_cross_msg_linked++;
        }

        /* Algorithm 5 insider coordinator Shamir reconstruction (t=3 shares over F_q) */
        {
            cm_poly_t m_a1, m_a2, sh[3], coord_rec;
            cm_sample_bounded(&m_a1, "v1-thr1", seed, 32, 20, 10);
            cm_sample_bounded(&m_a2, "v1-thr2", seed, 32, 21, 10);
            for (int u = 0; u < 3; ++u) {
                int32_t xv = u + 1;
                int32_t xv2 = fq_mul(xv, xv);
                for (int k = 0; k < CM_N; ++k) {
                    int32_t val = fq_norm(pi_s0[0].coeffs[k]);
                    val = fq_add(val, fq_mul(fq_norm(m_a1.coeffs[k]), xv));
                    val = fq_add(val, fq_mul(fq_norm(m_a2.coeffs[k]), xv2));
                    sh[u].coeffs[k] = val;
                }
            }
            for (int k = 0; k < CM_N; ++k) {
                int32_t v = fq_mul(3, sh[0].coeffs[k]);
                v = fq_sub(v, fq_mul(3, sh[1].coeffs[k]));
                v = fq_add(v, sh[2].coeffs[k]);
                coord_rec.coeffs[k] = v;
            }
            if (cm_poly_eq(&coord_rec, &pi_s0[0])) rep->alg5_coordinator_shamir_reconstruct++;
        }
    }

    rep->two_sig_solve_gamma6_ms = (solved_count > 0) ? (total_solve_ms / (double)solved_count) : 0.0;
    free(ring_v0);
    free(ring_v1);
}

/* =========================================================================
 * 2. DAP-SDK CRIN/v2 Verifier Model (chipmunk_ring.c lines 860-1069)
 *    Local simulation at d=128, k=2, l=2, eta=1, phi=88 with q=3168257.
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
    /* Mirrors chipmunk_ring.c lines 921 and 1002: bound taken from wire header unless pinned */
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
 * 3. DAP-SDK MRNG/v1 Full Protocol & 4. Candidate Repair SF-ChipmunkRing
 * ========================================================================= */
#define MRING_WC          37
#define MRING_BETA_W      13
#define MRING_RESP_BOUND  524288
#define MRING_MASK_BOUND  (MRING_RESP_BOUND + MRING_WC * MRING_BETA_W) /* 524769 */
#define MRING_MAX_DEPTH   7  /* covers up to N = 64 -> 2N = 128 = 2^7 */
#define MAX_BENCH_N       64

typedef struct {
    int mring_honest_verify_n16_t1;
    int mring_honest_verify_n64_t32;
    int mring_single_ypk_deanonymized;
    int mring_fold_seed_subset_recovered_n16_t8;
    int mring_fold_seed_subset_recovered_n64_t32;
    int mring_same_ring_tag_linked;
    int mring_anon_wrapper_cross_ring_linked;
    int mring_posthoc_corrupted_cb_accepted;
    int mring_prover_arbitrary_cb_accepted;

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
    double mring_sign_n64_ms;
    double mring_verify_n64_ms;
    double sf_sign_n16_ms;
    double sf_verify_n16_ms;
    double sf_sign_n64_ms;
    double sf_verify_n64_ms;
    double seed_extract_n64_ms;

    uint32_t mring_wire_bytes[6]; /* N = 8, 16, 32, 64, 128, 256 */
    uint32_t sf_wire_bytes[6];
} mring_and_sf_report_t;

static uint32_t fold_depth_for(uint32_t n_ring) {
    uint32_t d = 0, v = 1;
    while (v < n_ring) { v <<= 1; ++d; }
    return d + 1u;
}

/* Exact MRNG/v1 wire size from README_MRNG.md Section 11: 33532 + D * 16896 */
static uint32_t mring_v1_wire_bytes(uint32_t n_ring) {
    uint32_t D = fold_depth_for(n_ring);
    return 33532u + D * 16896u;
}

/*
 * Exact wire size of benchmarked 1-row SF-ChipmunkRing profile (22-bit qpack = 1408 B/poly):
 *   Header (28 B) + 4 SHA3-256 digests (128 B) + T (1408 B) + Y'_pk (1408 B)
 *   + C_b (2 * 1408 = 2816 B) + 32 * C_Q1 (32 * (1408 top + 33 bot_12slots) = 46112 B)
 *   + z_X (6 * 1408 = 8448 B) + z_r (8448 B) + z_ip_r (8448 B)
 *   + combined z_rb (3 * 1408 = 4224 B) + combined z_rQ (3 * 1408 = 4224 B)
 *   + z_b (32 * N * 19 bits = 76 * N B)
 *   = 85692 + 76 * N bytes.
 */
static uint32_t sf_chipmunkring_wire_bytes(uint32_t n_ring) {
    return 85692u + 76u * n_ring;
}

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

/* -------------------- Complete C11 Reimplementation of MRNG/v1 -------------------- */
typedef struct {
    cm_poly_t a;
    cm_poly_t a_ntt;
    cm_poly_t H_prime_ntt[CM_K_PK];
} mring_vcom_gens_t;

static void mring_derive_vcom_gens(mring_vcom_gens_t *gens, const uint8_t ring_hash[32]) {
    for (uint32_t nonce = 0; ; ++nonce) {
        cm_sample_uniform(&gens->a, "mring-vcom-a", ring_hash, 32, nonce);
        gens->a_ntt = gens->a;
        cm_poly_ntt(&gens->a_ntt);
        int invertible = 1;
        for (int i = 0; i < CM_N; ++i) {
            if (gens->a_ntt.coeffs[i] == 0) { invertible = 0; break; }
        }
        if (invertible) break;
    }
    for (int j = 0; j < CM_K_PK; ++j) {
        cm_sample_uniform(&gens->H_prime_ntt[j], "mring-vcom-H", ring_hash, 32, (uint32_t)(10 + j));
        cm_poly_ntt(&gens->H_prime_ntt[j]);
    }
}

static void mring_vcom_commit(cm_poly_t *C_out, const mring_vcom_gens_t *gens,
                              const cm_poly_t *val, const cm_poly_t r[CM_K_PK]) {
    cm_poly_t v_ntt = *val, acc;
    cm_poly_ntt(&v_ntt);
    for (int i = 0; i < CM_N; ++i)
        acc.coeffs[i] = fq_mul(gens->a_ntt.coeffs[i], v_ntt.coeffs[i]);
    for (int j = 0; j < CM_K_PK; ++j) {
        cm_poly_t r_ntt = r[j];
        cm_poly_ntt(&r_ntt);
        for (int i = 0; i < CM_N; ++i)
            acc.coeffs[i] = fq_add(acc.coeffs[i], fq_mul(gens->H_prime_ntt[j].coeffs[i], r_ntt.coeffs[i]));
    }
    cm_poly_invntt(&acc);
    *C_out = acc;
}

static int mring_vcom_open(cm_poly_t *val_out, const cm_poly_t *C,
                           const mring_vcom_gens_t *gens, const cm_poly_t r[CM_K_PK]) {
    cm_poly_t h_ntt, res, a_inv;
    memset(&h_ntt, 0, sizeof(h_ntt));
    for (int j = 0; j < CM_K_PK; ++j) {
        cm_poly_t r_ntt = r[j];
        cm_poly_ntt(&r_ntt);
        for (int i = 0; i < CM_N; ++i)
            h_ntt.coeffs[i] = fq_add(h_ntt.coeffs[i], fq_mul(gens->H_prime_ntt[j].coeffs[i], r_ntt.coeffs[i]));
    }
    cm_poly_invntt(&h_ntt);
    cm_poly_sub(&res, C, &h_ntt);
    if (cm_poly_inv(&a_inv, &gens->a) != 0) return -1;
    cm_poly_mul(val_out, &a_inv, &res);
    return 0;
}

static void mring_fold_derive_opening(cm_poly_t r_out[CM_K_PK], const uint8_t fold_seed[32],
                                      uint32_t round_idx, uint32_t side, uint32_t y_deg) {
    for (uint32_t k = 0; k < CM_K_PK; ++k) {
        uint32_t idx = (((round_idx * 2u + side) * (uint32_t)CM_EXT_DEG + y_deg) * (uint32_t)CM_K_PK) + k;
        cm_sample_bounded(&r_out[k], "mring-fold-open-v1", fold_seed, 32, idx, MRING_BETA_W);
    }
}

static void mring_ext_vcom_commit(cm_ext_t *C_out, const mring_vcom_gens_t *gens,
                                  const cm_ext_t *val, const uint8_t fold_seed[32],
                                  uint32_t round_idx, uint32_t side) {
    for (uint32_t u = 0; u < CM_EXT_DEG; ++u) {
        cm_poly_t r[CM_K_PK];
        mring_fold_derive_opening(r, fold_seed, round_idx, side, u);
        mring_vcom_commit(&C_out->c[u], gens, &val->c[u], r);
    }
}

static int mring_ext_vcom_open(cm_ext_t *val_out, const cm_ext_t *C,
                               const mring_vcom_gens_t *gens, const uint8_t fold_seed[32],
                               uint32_t round_idx, uint32_t side) {
    for (uint32_t u = 0; u < CM_EXT_DEG; ++u) {
        cm_poly_t r[CM_K_PK];
        mring_fold_derive_opening(r, fold_seed, round_idx, side, u);
        if (mring_vcom_open(&val_out->c[u], &C->c[u], gens, r) != 0) return -1;
    }
    return 0;
}

static void mring_round_fs(uint8_t fs_out[32], const uint8_t fs_seed[32], uint32_t r,
                           const cm_ext_t *C_L, const cm_ext_t *C_R) {
    shake256_ctx_t h;
    shake256_init(&h);
    shake256_absorb(&h, "mring-fold-round-fs", 19);
    shake256_absorb(&h, fs_seed, 32);
    shake256_absorb(&h, &r, sizeof(r));
    shake256_absorb(&h, C_L, sizeof(cm_ext_t));
    shake256_absorb(&h, C_R, sizeof(cm_ext_t));
    shake256_squeeze(&h, fs_out, 32);
}

static int64_t mring_leaf_bound(uint32_t depth) {
    int64_t b = 1;
    for (uint32_t i = 0; i < depth; ++i) b *= MRING_WC;
    return b;
}

static void mring_sample_leaf_mask(int64_t mask_out[CM_N], const uint8_t fold_seed[32], int64_t bound) {
    shake256_ctx_t h;
    shake256_init(&h);
    shake256_absorb(&h, "mring-leaf-mask-v1", 18);
    shake256_absorb(&h, fold_seed, 32);
    uint64_t span = (uint64_t)(2 * bound + 1);
    for (int i = 0; i < CM_N; ++i) {
        uint64_t v = (uint64_t)xof_u32(&h) | ((uint64_t)xof_u32(&h) << 32);
        mask_out[i] = (int64_t)(v % span) - bound;
    }
}

static int cm_ext_eq(const cm_ext_t *a, const cm_ext_t *b) {
    for (int u = 0; u < CM_EXT_DEG; ++u)
        if (!cm_poly_eq(&a->c[u], &b->c[u])) return 0;
    return 1;
}

typedef struct {
    uint32_t  n_ring;
    uint32_t  threshold;
    uint32_t  fold_depth;
    uint8_t   ring_hash[32];
    uint8_t   ctx_hash[32];
    uint8_t   msg_hash[32];
    uint8_t   fs_seed[32];
    cm_poly_t T_tag;
    cm_poly_t C_b;
    cm_poly_t Y_pk;
    uint8_t   fold_opening_seed[32];
    cm_ext_t  C_L[MRING_MAX_DEPTH];
    cm_ext_t  C_R[MRING_MAX_DEPTH];
    cm_ext_t  a_star;
    cm_ext_t  b_star;
    int64_t   leaf_mask[CM_N];
    cm_poly_t z_x[CM_K_PK];
    cm_poly_t c_star;
} mring_full_sig_t;

static void mring_derive_AT_ring_bound(cm_poly_t A_T[CM_K_PK],
                                       const uint8_t ring_hash[32],
                                       const uint8_t ctx_hash[32]) {
    uint8_t both[64];
    memcpy(both, ring_hash, 32);
    memcpy(both + 32, ctx_hash, 32);
    for (int j = 0; j < CM_K_PK; ++j)
        cm_sample_uniform(&A_T[j], "chipmunk-mring-AT-v1", both, 64, (uint32_t)j);
}

static void mring_compute_fs_seed(uint8_t fs_out[32],
                                  const uint8_t rh[32], const uint8_t ch[32], const uint8_t mh[32],
                                  const cm_poly_t *T_tag, const cm_poly_t *C_b) {
    shake256_ctx_t h;
    shake256_init(&h);
    shake256_absorb(&h, "mring-fs-seed-v1", 16);
    shake256_absorb(&h, rh, 32);
    shake256_absorb(&h, ch, 32);
    shake256_absorb(&h, mh, 32);
    shake256_absorb(&h, T_tag, sizeof(cm_poly_t));
    shake256_absorb(&h, C_b, sizeof(cm_poly_t));
    shake256_squeeze(&h, fs_out, 32);
}

static void mring_eval_public_P_and_rho(cm_ext_t *P_vec, cm_ext_t *rho_out,
                                        const cm_poly_t *c, uint32_t t,
                                        const cm_poly_t *Y_pk,
                                        const cm_poly_t *ring_pks, uint32_t n_ring,
                                        uint32_t pad_len) {
    cm_poly_t c2, c3, c3_ntt;
    cm_poly_mul(&c2, c, c);
    cm_poly_mul(&c3, &c2, c);
    c3_ntt = c3;
    cm_poly_ntt(&c3_ntt);

    memset(P_vec, 0, pad_len * sizeof(cm_ext_t));
    for (uint32_t i = 0; i < n_ring; ++i) {
        cm_poly_t p_ntt = ring_pks[i], prod, sum;
        cm_poly_ntt(&p_ntt);
        for (int k = 0; k < CM_N; ++k)
            prod.coeffs[k] = fq_mul(c3_ntt.coeffs[k], p_ntt.coeffs[k]);
        cm_poly_invntt(&prod);
        cm_poly_add(&sum, c, &prod);
        cm_ext_embed(&P_vec[i], &sum);
        cm_ext_embed(&P_vec[n_ring + i], &c2);
    }

    cm_poly_t y_ntt = *Y_pk, c3y, rho_base;
    cm_poly_ntt(&y_ntt);
    for (int k = 0; k < CM_N; ++k)
        c3y.coeffs[k] = fq_mul(c3_ntt.coeffs[k], y_ntt.coeffs[k]);
    cm_poly_invntt(&c3y);
    for (int k = 0; k < CM_N; ++k)
        rho_base.coeffs[k] = fq_add(fq_mul(fq_norm(c->coeffs[k]), (int32_t)t), c3y.coeffs[k]);
    cm_ext_embed(rho_out, &rho_base);
}

static int mring_full_sign(mring_full_sig_t *sig,
                           const cm_poly_t A_pk_ntt[CM_K_PK],
                           const cm_poly_t *ring_pks,
                           const cm_poly_t (*ring_sks)[CM_K_PK],
                           const uint8_t *b_ind,
                           uint32_t n_ring, uint32_t threshold,
                           const uint8_t *ctx, size_t ctx_len,
                           const uint8_t *msg, size_t msg_len,
                           const uint8_t master_seed[32],
                           const cm_poly_t *override_cb) {
    memset(sig, 0, sizeof(*sig));
    uint32_t depth = fold_depth_for(n_ring);
    if (depth > MRING_MAX_DEPTH) return -1;
    uint32_t pad_len = 1u << depth;

    sig->n_ring = n_ring;
    sig->threshold = threshold;
    sig->fold_depth = depth;
    sha3_256(sig->ring_hash, ring_pks, n_ring * sizeof(cm_poly_t));
    sha3_256(sig->ctx_hash, ctx, ctx_len);
    sha3_256(sig->msg_hash, msg, msg_len);

    cm_poly_t A_T[CM_K_PK], A_T_ntt[CM_K_PK], X[CM_K_PK];
    mring_derive_AT_ring_bound(A_T, sig->ring_hash, sig->ctx_hash);
    for (int j = 0; j < CM_K_PK; ++j) {
        A_T_ntt[j] = A_T[j];
        cm_poly_ntt(&A_T_ntt[j]);
    }
    memset(X, 0, sizeof(X));
    for (uint32_t i = 0; i < n_ring; ++i)
        if (b_ind[i])
            for (int j = 0; j < CM_K_PK; ++j) cm_poly_add(&X[j], &X[j], &ring_sks[i][j]);

    cm_rel_eval_pre_ntt(&sig->Y_pk, A_pk_ntt, X);
    cm_rel_eval_pre_ntt(&sig->T_tag, A_T_ntt, X);

    mring_vcom_gens_t gens;
    mring_derive_vcom_gens(&gens, sig->ring_hash);

    if (override_cb) {
        sig->C_b = *override_cb;
    } else {
        cm_poly_t b_poly, r_b[CM_K_PK];
        memset(&b_poly, 0, sizeof(b_poly));
        for (uint32_t i = 0; i < n_ring; ++i) b_poly.coeffs[i] = b_ind[i];
        for (int j = 0; j < CM_K_PK; ++j)
            cm_sample_bounded(&r_b[j], "mring-rb", master_seed, 32, (uint32_t)j, MRING_BETA_W);
        mring_vcom_commit(&sig->C_b, &gens, &b_poly, r_b);
    }

    mring_compute_fs_seed(sig->fs_seed, sig->ring_hash, sig->ctx_hash, sig->msg_hash,
                          &sig->T_tag, &sig->C_b);
    derive_seed32(sig->fold_opening_seed, "mring-fold-seed", 0,
                  (uint32_t)master_seed[0] | ((uint32_t)master_seed[1] << 8)
                  | ((uint32_t)master_seed[2] << 16) | ((uint32_t)master_seed[3] << 24));

    cm_poly_t c_fs;
    cm_sample_ternary(&c_fs, "mring-c-v1", sig->fs_seed, 32, MRING_WC);

    cm_ext_t *b_vec = (cm_ext_t *)calloc(pad_len, sizeof(cm_ext_t));
    cm_ext_t *P_vec = (cm_ext_t *)calloc(pad_len, sizeof(cm_ext_t));
    for (uint32_t i = 0; i < n_ring; ++i) {
        b_vec[i].c[0].coeffs[0] = (int32_t)b_ind[i];
        b_vec[n_ring + i].c[0].coeffs[0] = (int32_t)b_ind[i] * ((int32_t)b_ind[i] - 1);
    }
    cm_ext_t rho;
    mring_eval_public_P_and_rho(P_vec, &rho, &c_fs, threshold, &sig->Y_pk,
                                ring_pks, n_ring, pad_len);

    uint32_t cur_len = pad_len;
    for (uint32_t r = 0; r < depth; ++r) {
        uint32_t h = cur_len >> 1;
        cm_ext_t L, R;
        memset(&L, 0, sizeof(L));
        memset(&R, 0, sizeof(R));
        for (uint32_t j = 0; j < h; ++j) {
            cm_ext_t pr1, pr2;
            cm_ext_mul(&pr1, &b_vec[j], &P_vec[h + j]);
            cm_ext_add(&L, &L, &pr1);
            cm_ext_mul(&pr2, &b_vec[h + j], &P_vec[j]);
            cm_ext_add(&R, &R, &pr2);
        }
        mring_ext_vcom_commit(&sig->C_L[r], &gens, &L, sig->fold_opening_seed, r, 0);
        mring_ext_vcom_commit(&sig->C_R[r], &gens, &R, sig->fold_opening_seed, r, 1);

        uint8_t rfs[32];
        mring_round_fs(rfs, sig->fs_seed, r, &sig->C_L[r], &sig->C_R[r]);
        int32_t x[CM_EXT_DEG], x_inv[CM_EXT_DEG];
        sample_full_fq6_challenge(x, rfs, 0);
        fq6_inv_scalar(x_inv, x);

        for (uint32_t j = 0; j < h; ++j) {
            cm_ext_t xb, xinvp;
            cm_ext_mul_scalar(&xb, x, &b_vec[h + j]);
            cm_ext_add(&b_vec[j], &b_vec[j], &xb);
            cm_ext_mul_scalar(&xinvp, x_inv, &P_vec[h + j]);
            cm_ext_add(&P_vec[j], &P_vec[j], &xinvp);
        }
        cm_ext_t xinvL, xR, lsum;
        cm_ext_mul_scalar(&xinvL, x_inv, &L);
        cm_ext_mul_scalar(&xR, x, &R);
        cm_ext_add(&lsum, &xinvL, &xR);
        cm_ext_add(&rho, &rho, &lsum);
        cur_len = h;
    }

    sig->a_star = P_vec[0];
    sig->b_star = b_vec[0];
    int64_t lbound = mring_leaf_bound(depth);
    mring_sample_leaf_mask(sig->leaf_mask, sig->fold_opening_seed, lbound);
    for (int k = 0; k < CM_N; ++k)
        sig->b_star.c[0].coeffs[k] = fq_add(fq_norm(sig->b_star.c[0].coeffs[k]),
                                            fq_norm(sig->leaf_mask[k]));

    free(b_vec);
    free(P_vec);

    /* Bind block (chipmunk_mring.c lines 705-757) */
    for (uint32_t att = 0; att < 2048; ++att) {
        uint8_t bseed[36];
        memcpy(bseed, master_seed, 32);
        memcpy(bseed + 32, &att, 4);
        cm_poly_t rho_x[CM_K_PK], M_pk, M_T;
        for (int j = 0; j < CM_K_PK; ++j)
            cm_sample_bounded(&rho_x[j], "mring-bind-mask-v1", bseed, 36, (uint32_t)j, MRING_MASK_BOUND);
        cm_rel_eval_pre_ntt(&M_pk, A_pk_ntt, rho_x);
        cm_rel_eval_pre_ntt(&M_T, A_T_ntt, rho_x);

        uint8_t bind_fs[32];
        shake256_ctx_t h;
        shake256_init(&h);
        shake256_absorb(&h, "mring-bind-fs-v1", 16);
        shake256_absorb(&h, sig->fs_seed, 32);
        shake256_absorb(&h, &c_fs, sizeof(cm_poly_t));
        shake256_absorb(&h, &M_pk, sizeof(cm_poly_t));
        shake256_absorb(&h, &M_T, sizeof(cm_poly_t));
        shake256_absorb(&h, &sig->Y_pk, sizeof(cm_poly_t));
        shake256_absorb(&h, &sig->T_tag, sizeof(cm_poly_t));
        shake256_absorb(&h, sig->C_L, depth * sizeof(cm_ext_t));
        shake256_absorb(&h, sig->C_R, depth * sizeof(cm_ext_t));
        shake256_absorb(&h, &sig->a_star, sizeof(cm_ext_t));
        shake256_absorb(&h, &sig->b_star, sizeof(cm_ext_t));
        shake256_squeeze(&h, bind_fs, 32);

        cm_sample_ternary(&sig->c_star, "mring-cstar-v1", bind_fs, 32, MRING_WC);
        int ok = 1;
        for (int j = 0; j < CM_K_PK; ++j) {
            cm_poly_t prod;
            cm_poly_mul(&prod, &sig->c_star, &X[j]);
            cm_poly_add(&sig->z_x[j], &rho_x[j], &prod);
            if (cm_poly_inf_norm(&sig->z_x[j]) >= MRING_RESP_BOUND) { ok = 0; break; }
        }
        if (ok) return 0;
    }
    return -1;
}

static int mring_full_verify(const mring_full_sig_t *sig,
                             const cm_poly_t A_pk_ntt[CM_K_PK],
                             const cm_poly_t *ring_pks, uint32_t n_ring,
                             const uint8_t *ctx, size_t ctx_len,
                             const uint8_t *msg, size_t msg_len) {
    uint32_t depth = fold_depth_for(n_ring);
    if (sig->n_ring != n_ring || sig->fold_depth != depth || depth > MRING_MAX_DEPTH) return -1;

    uint8_t rh[32], ch[32], mh[32], fs_chk[32];
    sha3_256(rh, ring_pks, n_ring * sizeof(cm_poly_t));
    sha3_256(ch, ctx, ctx_len);
    sha3_256(mh, msg, msg_len);
    if (memcmp(rh, sig->ring_hash, 32) != 0 ||
        memcmp(ch, sig->ctx_hash, 32) != 0 ||
        memcmp(mh, sig->msg_hash, 32) != 0) return -1;

    /* Mirrors s_mring_verify_core lines 909-920: C_b checked ONLY inside fs_seed, never opened */
    mring_compute_fs_seed(fs_chk, rh, ch, mh, &sig->T_tag, &sig->C_b);
    if (memcmp(fs_chk, sig->fs_seed, 32) != 0) return -1;

    mring_vcom_gens_t gens;
    mring_derive_vcom_gens(&gens, rh);
    cm_poly_t c_fs;
    cm_sample_ternary(&c_fs, "mring-c-v1", sig->fs_seed, 32, MRING_WC);

    uint32_t pad_len = 1u << depth;
    cm_ext_t *P_vec = (cm_ext_t *)calloc(pad_len, sizeof(cm_ext_t));
    cm_ext_t rho;
    mring_eval_public_P_and_rho(P_vec, &rho, &c_fs, sig->threshold, &sig->Y_pk,
                                ring_pks, n_ring, pad_len);

    uint32_t cur_len = pad_len;
    for (uint32_t r = 0; r < depth; ++r) {
        uint8_t rfs[32];
        mring_round_fs(rfs, sig->fs_seed, r, &sig->C_L[r], &sig->C_R[r]);
        cm_ext_t L, R;
        if (mring_ext_vcom_open(&L, &sig->C_L[r], &gens, sig->fold_opening_seed, r, 0) != 0 ||
            mring_ext_vcom_open(&R, &sig->C_R[r], &gens, sig->fold_opening_seed, r, 1) != 0) {
            free(P_vec);
            return -1;
        }
        int32_t x[CM_EXT_DEG], x_inv[CM_EXT_DEG];
        sample_full_fq6_challenge(x, rfs, 0);
        fq6_inv_scalar(x_inv, x);

        uint32_t h = cur_len >> 1;
        for (uint32_t j = 0; j < h; ++j) {
            cm_ext_t xinvp;
            cm_ext_mul_scalar(&xinvp, x_inv, &P_vec[h + j]);
            cm_ext_add(&P_vec[j], &P_vec[j], &xinvp);
        }
        cm_ext_t xinvL, xR, lsum;
        cm_ext_mul_scalar(&xinvL, x_inv, &L);
        cm_ext_mul_scalar(&xR, x, &R);
        cm_ext_add(&lsum, &xinvL, &xR);
        cm_ext_add(&rho, &rho, &lsum);
        cur_len = h;
    }

    if (!cm_ext_eq(&P_vec[0], &sig->a_star)) {
        free(P_vec);
        return -1;
    }
    free(P_vec);

    int64_t lbound = mring_leaf_bound(depth);
    for (int k = 0; k < CM_N; ++k) {
        int64_t v = sig->leaf_mask[k];
        if (v < -lbound || v > lbound) return -1;
    }

    cm_ext_t b_unmask = sig->b_star, prod;
    for (int k = 0; k < CM_N; ++k)
        b_unmask.c[0].coeffs[k] = fq_sub(fq_norm(b_unmask.c[0].coeffs[k]),
                                         fq_norm(sig->leaf_mask[k]));
    cm_ext_mul(&prod, &b_unmask, &sig->a_star);
    if (!cm_ext_eq(&prod, &rho)) return -1;

    /* Bind verification (s_mring_verify_core lines 989-1085) */
    for (int j = 0; j < CM_K_PK; ++j)
        if (cm_poly_inf_norm(&sig->z_x[j]) >= MRING_RESP_BOUND) return -1;

    cm_poly_t A_T[CM_K_PK], A_T_ntt[CM_K_PK], M_pk, M_T, cY, cT, c_chk;
    mring_derive_AT_ring_bound(A_T, rh, ch);
    for (int j = 0; j < CM_K_PK; ++j) {
        A_T_ntt[j] = A_T[j];
        cm_poly_ntt(&A_T_ntt[j]);
    }
    cm_rel_eval_pre_ntt(&M_pk, A_pk_ntt, sig->z_x);
    cm_poly_mul(&cY, &sig->c_star, &sig->Y_pk);
    cm_poly_sub(&M_pk, &M_pk, &cY);

    cm_rel_eval_pre_ntt(&M_T, A_T_ntt, sig->z_x);
    cm_poly_mul(&cT, &sig->c_star, &sig->T_tag);
    cm_poly_sub(&M_T, &M_T, &cT);

    uint8_t bind_fs[32];
    shake256_ctx_t h;
    shake256_init(&h);
    shake256_absorb(&h, "mring-bind-fs-v1", 16);
    shake256_absorb(&h, sig->fs_seed, 32);
    shake256_absorb(&h, &c_fs, sizeof(cm_poly_t));
    shake256_absorb(&h, &M_pk, sizeof(cm_poly_t));
    shake256_absorb(&h, &M_T, sizeof(cm_poly_t));
    shake256_absorb(&h, &sig->Y_pk, sizeof(cm_poly_t));
    shake256_absorb(&h, &sig->T_tag, sizeof(cm_poly_t));
    shake256_absorb(&h, sig->C_L, depth * sizeof(cm_ext_t));
    shake256_absorb(&h, sig->C_R, depth * sizeof(cm_ext_t));
    shake256_absorb(&h, &sig->a_star, sizeof(cm_ext_t));
    shake256_absorb(&h, &sig->b_star, sizeof(cm_ext_t));
    shake256_squeeze(&h, bind_fs, 32);

    cm_sample_ternary(&c_chk, "mring-cstar-v1", bind_fs, 32, MRING_WC);
    return cm_poly_eq(&c_chk, &sig->c_star) ? 0 : -1;
}

/* Complete passive-observer Leak 3B extraction from an MRNG/v1 wire signature */
static int mring_extract_subset_from_wire(uint8_t *b_out,
                                          const mring_full_sig_t *sig,
                                          const cm_poly_t *ring_pks,
                                          uint32_t n_ring,
                                          int32_t *mat, int32_t *rhs, int32_t *sol) {
    uint32_t Hcur = n_ring / 2u;
    mring_vcom_gens_t gens;
    mring_derive_vcom_gens(&gens, sig->ring_hash);

    /* 1. Derive round-1 openings from on-wire fold_opening_seed and open C_L[1].c[0], C_R[1].c[0] */
    cm_poly_t r_L1[CM_K_PK], r_R1[CM_K_PK], L1_c0, R1_c0;
    mring_fold_derive_opening(r_L1, sig->fold_opening_seed, 1u, 0u, 0u);
    mring_fold_derive_opening(r_R1, sig->fold_opening_seed, 1u, 1u, 0u);
    if (mring_vcom_open(&L1_c0, &sig->C_L[1].c[0], &gens, r_L1) != 0) return -1;
    if (mring_vcom_open(&R1_c0, &sig->C_R[1].c[0], &gens, r_R1) != 0) return -1;

    /* 2. Recompute round-0 public challenge x_0^{-1} and Y^0 limb of P^{(1)}_i = (c + c^3 pk_i) + x_0^{-1} c^2 */
    cm_poly_t c_fs, c2, c3, c3_ntt;
    cm_sample_ternary(&c_fs, "mring-c-v1", sig->fs_seed, 32, MRING_WC);
    cm_poly_mul(&c2, &c_fs, &c_fs);
    cm_poly_mul(&c3, &c2, &c_fs);
    c3_ntt = c3;
    cm_poly_ntt(&c3_ntt);

    uint8_t rfs0[32];
    mring_round_fs(rfs0, sig->fs_seed, 0u, &sig->C_L[0], &sig->C_R[0]);
    int32_t x0[CM_EXT_DEG], x0_inv[CM_EXT_DEG];
    sample_full_fq6_challenge(x0, rfs0, 0);
    if (fq6_inv_scalar(x0_inv, x0) != 0) return -1;

    cm_poly_t P1_c0[MAX_BENCH_N];
    for (uint32_t i = 0; i < n_ring; ++i) {
        cm_poly_t pk_ntt = ring_pks[i], prod;
        cm_poly_ntt(&pk_ntt);
        for (int k = 0; k < CM_N; ++k)
            prod.coeffs[k] = fq_mul(c3_ntt.coeffs[k], pk_ntt.coeffs[k]);
        cm_poly_invntt(&prod);
        for (int k = 0; k < CM_N; ++k) {
            int32_t v = fq_add(fq_norm(c_fs.coeffs[k]), prod.coeffs[k]);
            P1_c0[i].coeffs[k] = fq_add(v, fq_mul(x0_inv[0], c2.coeffs[k]));
        }
    }

    /* 3. Solve two (N/2 x N/2) linear systems over F_q for low and high halves of b */
    memset(b_out, 0, n_ring);
    for (uint32_t r = 0; r < Hcur; ++r) {
        rhs[r] = L1_c0.coeffs[r];
        for (uint32_t c = 0; c < Hcur; ++c) mat[r * Hcur + c] = P1_c0[Hcur + c].coeffs[r];
    }
    if (fq_solve_linear_system((int)Hcur, mat, rhs, sol) != 0) return -1;
    for (uint32_t j = 0; j < Hcur; ++j) b_out[j] = (uint8_t)sol[j];

    for (uint32_t r = 0; r < Hcur; ++r) {
        rhs[r] = R1_c0.coeffs[r];
        for (uint32_t c = 0; c < Hcur; ++c) mat[r * Hcur + c] = P1_c0[c].coeffs[r];
    }
    if (fq_solve_linear_system((int)Hcur, mat, rhs, sol) != 0) return -1;
    for (uint32_t j = 0; j < Hcur; ++j) b_out[Hcur + j] = (uint8_t)sol[j];

    return 0;
}

/* -------------------- SF-ChipmunkRing Concrete Proof Struct (Drop-In 1-Row Profile) -------------------- */
#define SF_R_COM    3  /* 3 R_q columns -> (1-row top, 1-row bot); full 128+-bit MSIS binding widens top to 3 rows */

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

        int32_t gamma_s[CM_K_REP], gamma_sum_s = 0;
        for (int m = 0; m < CM_K_REP; ++m) {
            (void)sample_short_fq_challenge(&gamma_s[m], sig->fs_root, (uint32_t)m);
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

    sf_q1_com_t CQ0_comb;
    sf_q1_bdlop(&CQ0_comb, sys, quad_sum_12, sig->z_rQ);
    for (int m = 0; m < CM_K_REP; ++m) {
        for (int k = 0; k < CM_N; ++k)
            CQ0_comb.top.coeffs[k] = fq_sub(CQ0_comb.top.coeffs[k], fq_mul(gamma_q[m], sig->C_Q1[m].top.coeffs[k]));
        for (int j = 0; j < 2 * CM_EXT_DEG; ++j)
            CQ0_comb.bot12[j] = fq_sub(CQ0_comb.bot12[j], fq_mul(gamma_q[m], sig->C_Q1[m].bot12[j]));
    }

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

    /* Pool of 65 keypairs for SF-ChipmunkRing (beta_w = 1) and MRNG/v1 (beta_w = 13) */
    cm_poly_t *sf_pks = (cm_poly_t *)calloc(65, sizeof(cm_poly_t));
    cm_poly_t (*sf_sks)[CM_K_PK] = (cm_poly_t (*)[CM_K_PK])calloc(65, sizeof(cm_poly_t) * CM_K_PK);
    cm_poly_t *mr_pks = (cm_poly_t *)calloc(65, sizeof(cm_poly_t));
    cm_poly_t (*mr_sks)[CM_K_PK] = (cm_poly_t (*)[CM_K_PK])calloc(65, sizeof(cm_poly_t) * CM_K_PK);

    for (uint32_t i = 0; i < 65; ++i) {
        uint8_t kseed[32];
        derive_seed32(kseed, "pool-kp", i, 777);
        for (int j = 0; j < CM_K_PK; ++j) {
            cm_sample_bounded(&sf_sks[i][j], "sf-lrs-keygen", kseed, 32, (uint32_t)j, CM_BETA_W);
            cm_sample_bounded(&mr_sks[i][j], "chipmunk-lrs-keygen", kseed, 32, (uint32_t)j, MRING_BETA_W);
        }
        cm_rel_eval_pre_ntt(&sf_pks[i], sys->A_pk_ntt, sf_sks[i]);
        cm_rel_eval_pre_ntt(&mr_pks[i], sys->A_pk_ntt, mr_sks[i]);
    }

    mring_full_sig_t *msig = (mring_full_sig_t *)calloc(1, sizeof(mring_full_sig_t));
    mring_full_sig_t *msig2 = (mring_full_sig_t *)calloc(1, sizeof(mring_full_sig_t));
    sf_full_sig_t *sig = (sf_full_sig_t *)calloc(1, sizeof(sf_full_sig_t));
    sf_full_sig_t *sig2 = (sf_full_sig_t *)calloc(1, sizeof(sf_full_sig_t));
    int32_t *mat = (int32_t *)calloc(32 * 32, sizeof(int32_t));
    int32_t *rhs = (int32_t *)calloc(32, sizeof(int32_t));
    int32_t *sol = (int32_t *)calloc(32, sizeof(int32_t));

    const uint8_t ctx_bytes[] = "cellframe-epoch-2026-dao";
    const uint8_t msg_bytes[] = "proposal-42-approve";
    const uint8_t msg2_bytes[] = "proposal-42-second-tx";
    LARGE_INTEGER t0, t1;
    double mr_sign16_tot = 0.0, mr_ver16_tot = 0.0;
    double mr_sign64_tot = 0.0, mr_ver64_tot = 0.0;
    double sf_sign16_tot = 0.0, sf_ver16_tot = 0.0;
    double sf_sign64_tot = 0.0, sf_ver64_tot = 0.0;
    double seed_ext64_tot = 0.0;

    for (uint32_t tr = 0; tr < TRIALS; ++tr) {
        uint8_t seed[32], seed_alt[32];
        derive_seed32(seed, "mring-sf-tr", tr, 0);
        derive_seed32(seed_alt, "mring-sf-tr-alt", tr, 1);
        uint32_t pi16 = tr % 16;
        uint8_t b16[16] = {0};
        b16[pi16] = 1;

        /* --- Complete MRNG/v1 1-of-16 Sign & Verify --- */
        QueryPerformanceCounter(&t0);
        int mr_s16 = mring_full_sign(msig, sys->A_pk_ntt, mr_pks, mr_sks,
                                     b16, 16, 1, ctx_bytes, sizeof(ctx_bytes) - 1,
                                     msg_bytes, sizeof(msg_bytes) - 1, seed, NULL);
        QueryPerformanceCounter(&t1);
        mr_sign16_tot += qpc_ms(t0, t1, freq);

        QueryPerformanceCounter(&t0);
        int mr_v16 = (mr_s16 == 0) ? mring_full_verify(msig, sys->A_pk_ntt, mr_pks, 16,
                                                       ctx_bytes, sizeof(ctx_bytes) - 1,
                                                       msg_bytes, sizeof(msg_bytes) - 1) : -1;
        QueryPerformanceCounter(&t1);
        mr_ver16_tot += qpc_ms(t0, t1, freq);
        if (mr_v16 == 0) rep->mring_honest_verify_n16_t1++;

        /* Leak 3A: O(N) signer identification directly from on-wire msig->Y_pk */
        {
            uint32_t id_mring = UINT32_MAX;
            for (uint32_t i = 0; i < 16; ++i)
                if (cm_poly_eq(&msig->Y_pk, &mr_pks[i])) id_mring = i;
            if (id_mring == pi16) rep->mring_single_ypk_deanonymized++;
        }

        /* 4A: Same-(ring, ctx) set-linking vs. 1-of-N anonymous wrapper cross-ring decoy change */
        {
            if (mring_full_sign(msig2, sys->A_pk_ntt, mr_pks, mr_sks,
                                b16, 16, 1, ctx_bytes, sizeof(ctx_bytes) - 1,
                                msg2_bytes, sizeof(msg2_bytes) - 1, seed_alt, NULL) == 0 &&
                cm_poly_eq(&msig->T_tag, &msig2->T_tag)) {
                rep->mring_same_ring_tag_linked++;
            }

            cm_poly_t mr_ring2[16];
            memcpy(mr_ring2, mr_pks, 16 * sizeof(cm_poly_t));
            uint32_t swap_slot = (pi16 + 1u) % 16u;
            mr_ring2[swap_slot] = mr_pks[64];
            if (mring_full_sign(msig2, sys->A_pk_ntt, mr_ring2, mr_sks,
                                b16, 16, 1, ctx_bytes, sizeof(ctx_bytes) - 1,
                                msg2_bytes, sizeof(msg2_bytes) - 1, seed_alt, NULL) == 0 &&
                cm_poly_eq(&msig->T_tag, &msig2->T_tag)) {
                rep->mring_anon_wrapper_cross_ring_linked++;
            }
        }

        /* 4B: Post-hoc wire C_b corruption (rejected by fs_seed) vs. signer-time arbitrary C'_b */
        {
            mring_full_sig_t posthoc = *msig;
            posthoc.C_b.coeffs[0] = fq_add(posthoc.C_b.coeffs[0], 1);
            if (mring_full_verify(&posthoc, sys->A_pk_ntt, mr_pks, 16,
                                  ctx_bytes, sizeof(ctx_bytes) - 1,
                                  msg_bytes, sizeof(msg_bytes) - 1) == 0) {
                rep->mring_posthoc_corrupted_cb_accepted++;
            }

            cm_poly_t arb_cb;
            cm_sample_uniform(&arb_cb, "mring-prover-arb-cb", seed, 32, 99);
            if (mring_full_sign(msig2, sys->A_pk_ntt, mr_pks, mr_sks,
                                b16, 16, 1, ctx_bytes, sizeof(ctx_bytes) - 1,
                                msg_bytes, sizeof(msg_bytes) - 1, seed_alt, &arb_cb) == 0 &&
                mring_full_verify(msig2, sys->A_pk_ntt, mr_pks, 16,
                                  ctx_bytes, sizeof(ctx_bytes) - 1,
                                  msg_bytes, sizeof(msg_bytes) - 1) == 0) {
                rep->mring_prover_arbitrary_cb_accepted++;
            }
        }

        /* Leak 3B (8-of-16): full MRNG/v1 sign + wire opening extraction */
        {
            uint8_t b16_t8[16] = {0}, b16_rec[16] = {0};
            for (uint32_t i = 0; i < 8; ++i) b16_t8[(tr + i) % 16] = 1;
            if (mring_full_sign(msig2, sys->A_pk_ntt, mr_pks, mr_sks,
                                b16_t8, 16, 8, ctx_bytes, sizeof(ctx_bytes) - 1,
                                msg_bytes, sizeof(msg_bytes) - 1, seed, NULL) == 0) {
                if (mring_extract_subset_from_wire(b16_rec, msig2, mr_pks, 16, mat, rhs, sol) == 0 &&
                    memcmp(b16_rec, b16_t8, 16) == 0) {
                    rep->mring_fold_seed_subset_recovered_n16_t8++;
                }
            }
        }

        /* Leak 3B & Full Timing (32-of-64): complete MRNG/v1 sign, verify, and wire opening extraction */
        {
            uint8_t b64_t32[64] = {0}, b64_rec[64] = {0};
            shake256_ctx_t bctx;
            shake256_init(&bctx);
            shake256_absorb(&bctx, seed, 32);
            uint32_t cnt = 0;
            while (cnt < 32) {
                uint32_t pos = xof_u32(&bctx) % 64u;
                if (!b64_t32[pos]) { b64_t32[pos] = 1; cnt++; }
            }

            QueryPerformanceCounter(&t0);
            int mr_s64 = mring_full_sign(msig2, sys->A_pk_ntt, mr_pks, mr_sks,
                                         b64_t32, 64, 32, ctx_bytes, sizeof(ctx_bytes) - 1,
                                         msg_bytes, sizeof(msg_bytes) - 1, seed, NULL);
            QueryPerformanceCounter(&t1);
            mr_sign64_tot += qpc_ms(t0, t1, freq);

            QueryPerformanceCounter(&t0);
            int mr_v64 = (mr_s64 == 0) ? mring_full_verify(msig2, sys->A_pk_ntt, mr_pks, 64,
                                                           ctx_bytes, sizeof(ctx_bytes) - 1,
                                                           msg_bytes, sizeof(msg_bytes) - 1) : -1;
            QueryPerformanceCounter(&t1);
            mr_ver64_tot += qpc_ms(t0, t1, freq);
            if (mr_v64 == 0) rep->mring_honest_verify_n64_t32++;

            QueryPerformanceCounter(&t0);
            int ext_rc = (mr_s64 == 0) ? mring_extract_subset_from_wire(b64_rec, msig2, mr_pks, 64,
                                                                        mat, rhs, sol) : -1;
            QueryPerformanceCounter(&t1);
            seed_ext64_tot += qpc_ms(t0, t1, freq);
            if (ext_rc == 0 && memcmp(b64_rec, b64_t32, 64) == 0)
                rep->mring_fold_seed_subset_recovered_n64_t32++;
        }

        /* --- Candidate Repair SF-ChipmunkRing (N=16, t=1 + cross-ring + privacy + binding) --- */
        cm_poly_t sf_ring2[16];
        memcpy(sf_ring2, sf_pks, 16 * sizeof(cm_poly_t));
        sf_ring2[(pi16 + 1u) % 16u] = sf_pks[64];

        QueryPerformanceCounter(&t0);
        int s_rc = sf_full_sign(sig, sys, sf_pks, sf_sks,
                                b16, 16, 1, ctx_bytes, sizeof(ctx_bytes) - 1,
                                msg_bytes, sizeof(msg_bytes) - 1, seed);
        QueryPerformanceCounter(&t1);
        sf_sign16_tot += qpc_ms(t0, t1, freq);

        QueryPerformanceCounter(&t0);
        int v_rc = (s_rc == 0) ? sf_full_verify(sig, sys, sf_pks, 16,
                                                ctx_bytes, sizeof(ctx_bytes) - 1,
                                                msg_bytes, sizeof(msg_bytes) - 1) : -1;
        QueryPerformanceCounter(&t1);
        sf_ver16_tot += qpc_ms(t0, t1, freq);
        if (v_rc == 0) rep->sf_honest_verify_n16_t1++;

        int ypk_hit = 0;
        for (uint32_t i = 0; i < 16; ++i)
            if (cm_poly_eq(&sig->Y_pk_blind, &sf_pks[i])) ypk_hit = 1;
        if (ypk_hit) rep->sf_ypk_match_rate_n16++;

        if (sf_full_sign(sig2, sys, sf_ring2, sf_sks,
                         b16, 16, 1, ctx_bytes, sizeof(ctx_bytes) - 1,
                         msg2_bytes, sizeof(msg2_bytes) - 1, seed_alt) == 0) {
            if (sf_full_verify(sig2, sys, sf_ring2, 16,
                               ctx_bytes, sizeof(ctx_bytes) - 1,
                               msg2_bytes, sizeof(msg2_bytes) - 1) == 0 &&
                cm_poly_eq(&sig->T_tag, &sig2->T_tag)) {
                rep->sf_cross_ring_tag_linked++;
            }
        }

        sf_full_sig_t tampered = *sig;
        tampered.C_b_bot.coeffs[0] = fq_add(tampered.C_b_bot.coeffs[0], 1);
        if (sf_full_verify(&tampered, sys, sf_pks, 16,
                           ctx_bytes, sizeof(ctx_bytes) - 1,
                           msg_bytes, sizeof(msg_bytes) - 1) != 0) {
            rep->sf_corrupted_cb_rejected++;
        }

        sf_full_sig_t outsider = *sig;
        memset(outsider.z_X, 0, sizeof(outsider.z_X));
        if (sf_full_verify(&outsider, sys, sf_pks, 16,
                           ctx_bytes, sizeof(ctx_bytes) - 1,
                           msg_bytes, sizeof(msg_bytes) - 1) == 0) {
            rep->sf_forged_without_sk_accepted++;
        }
    }

    /* SF-ChipmunkRing Threshold mode N=16, t=8 and N=64, t=32 + response-magnitude subset guess test */
    for (uint32_t tr = 0; tr < TRIALS; ++tr) {
        uint8_t seed[32];
        derive_seed32(seed, "sf-thr-tr", tr, 55);

        uint8_t b16_t8[16] = {0};
        for (uint32_t i = 0; i < 8; ++i) b16_t8[(tr + i) % 16] = 1;
        if (sf_full_sign(sig, sys, sf_pks, sf_sks,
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
        int s64 = sf_full_sign(sig, sys, sf_pks, sf_sks,
                               b64_t32, 64, 32, ctx_bytes, sizeof(ctx_bytes) - 1,
                               msg_bytes, sizeof(msg_bytes) - 1, seed);
        QueryPerformanceCounter(&t1);
        sf_sign64_tot += qpc_ms(t0, t1, freq);

        QueryPerformanceCounter(&t0);
        int v64 = (s64 == 0) ? sf_full_verify(sig, sys, sf_pks, 64,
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

    rep->mring_sign_n16_ms   = mr_sign16_tot / (double)TRIALS;
    rep->mring_verify_n16_ms = mr_ver16_tot / (double)TRIALS;
    rep->mring_sign_n64_ms   = mr_sign64_tot / (double)TRIALS;
    rep->mring_verify_n64_ms = mr_ver64_tot / (double)TRIALS;
    rep->sf_sign_n16_ms      = sf_sign16_tot / (double)TRIALS;
    rep->sf_verify_n16_ms    = sf_ver16_tot / (double)TRIALS;
    rep->sf_sign_n64_ms      = sf_sign64_tot / (double)TRIALS;
    rep->sf_verify_n64_ms    = sf_ver64_tot / (double)TRIALS;
    rep->seed_extract_n64_ms = seed_ext64_tot / (double)TRIALS;

    free(mat); free(rhs); free(sol);
    free(msig); free(msig2);
    free(sig); free(sig2);
    free(sf_pks); free(sf_sks);
    free(mr_pks); free(mr_sks);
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

    /* Algebraic self-test on 512-point negacyclic NTT & F_{q^6} inverse */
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

    printf("[1/3] Evaluating arXiv:2510.09617v1 specification with GAMMA=6 HOTS (%d trials)...\n", TRIALS);
    spec_v1_report_t r1;
    eval_spec_v1_algebra(&r1, freq);

    printf("[2/3] Evaluating local C11 model of dap-sdk CRIN/v2 verifier (%d trials)...\n", TRIALS);
    crin_v2_report_t r2;
    eval_crin_v2_verifier(&r2);

    printf("[3/3] Evaluating local C11 reimplementation of MRNG/v1 & candidate SF-ChipmunkRing (%d trials)...\n", TRIALS);
    mring_and_sf_report_t r3;
    eval_mring_v1_and_sf_repair(&r3, freq);

    printf("\n=== LOCAL C11 EVALUATION SUMMARY (%d TRIALS) ===\n", TRIALS);
    printf("Spec v1 (GAMMA=6): honest=%d/%d | 0-sig PK inv=%d/%d | 2-sig w/ CR-D3=%d/%d, if leaf reused 1st-pair=%d/%d (<=3-sig=%d/%d, %.4f ms) | Acorn Alg4 0-sk=%d/%d, Full Alg3 0-sk=%d/%d | 1-sig HOTS ID=%d/%d | X-msg link=%d/%d | Alg5 Shamir=%d/%d\n",
           r1.honest_verify_ok, TRIALS,
           r1.pk_direct_recovery_0sig_gamma6, TRIALS,
           r1.two_sig_recovery_with_crd3_counter, TRIALS,
           r1.two_sig_recovery_if_leaf_reused_first_pair, TRIALS,
           r1.three_sig_recovery_if_leaf_reused, TRIALS,
           r1.two_sig_solve_gamma6_ms,
           r1.acorn_alg4_public_only_accept, TRIALS,
           r1.full_alg3_zero_sk_forgery_accept, TRIALS,
           r1.single_sig_hots_signer_id, TRIALS,
           r1.secret_free_tag_cross_msg_linked, TRIALS,
           r1.alg5_coordinator_shamir_reconstruct, TRIALS);
    printf("CRIN v2 (d=128, q=3168257 model): honest=%d/%d | wire rice_bound_z 0-sk forgery=%d/%d (pinned reject=%d/%d) | unchecked key_image bypass=%d/%d\n",
           r2.honest_verify_ok, TRIALS,
           r2.header_bound_override_accept_without_sk, TRIALS,
           r2.patched_bound_reject_override, TRIALS,
           r2.unbound_key_image_unlinkable_accept, TRIALS);
    printf("MRNG v1 (full C11 reimpl): honest 1/16=%d/%d (sign %.3f ms, ver %.3f ms), 32/64=%d/%d (sign %.3f ms, ver %.3f ms)\n",
           r3.mring_honest_verify_n16_t1, TRIALS, r3.mring_sign_n16_ms, r3.mring_verify_n16_ms,
           r3.mring_honest_verify_n64_t32, TRIALS, r3.mring_sign_n64_ms, r3.mring_verify_n64_ms);
    printf("MRNG v1 wire/tag checks: 1/16 Y_pk ID=%d/%d | fold_seed subset 8/16=%d/%d, 32/64=%d/%d (full open+solve %.4f ms) | same-ring linked=%d/%d, anon-wrapper X-ring linked=%d/%d | posthoc C_b accept=%d/%d, signer arb C'_b accept=%d/%d\n",
           r3.mring_single_ypk_deanonymized, TRIALS,
           r3.mring_fold_seed_subset_recovered_n16_t8, TRIALS,
           r3.mring_fold_seed_subset_recovered_n64_t32, TRIALS,
           r3.seed_extract_n64_ms,
           r3.mring_same_ring_tag_linked, TRIALS,
           r3.mring_anon_wrapper_cross_ring_linked, TRIALS,
           r3.mring_posthoc_corrupted_cb_accepted, TRIALS,
           r3.mring_prover_arbitrary_cb_accepted, TRIALS);
    printf("SF-ChipmunkRing (1-row profile): honest 1/16=%d/%d (sign %.3f ms, ver %.3f ms), 32/64=%d/%d (sign %.3f ms, ver %.3f ms)\n",
           r3.sf_honest_verify_n16_t1, TRIALS, r3.sf_sign_n16_ms, r3.sf_verify_n16_ms,
           r3.sf_honest_verify_n64_t32, TRIALS, r3.sf_sign_n64_ms, r3.sf_verify_n64_ms);
    printf("SF-ChipmunkRing checks: Y'_pk match=%d/%d | subset guess 8/16=%d/%d, 32/64=%d/%d | X-ring linked=%d/%d | posthoc C_b rejected=%d/%d | 0-sk accept=%d/%d\n",
           r3.sf_ypk_match_rate_n16, TRIALS,
           r3.sf_fold_subset_recovered_n16_t8, TRIALS,
           r3.sf_fold_subset_recovered_n64_t32, TRIALS,
           r3.sf_cross_ring_tag_linked, TRIALS,
           r3.sf_corrupted_cb_rejected, TRIALS,
           r3.sf_forged_without_sk_accepted, TRIALS);

    FILE *fp = fopen("benchmark_results.json", "wb");
    if (!fp) return 1;
    fprintf(fp,
        "{\n"
        "  \"harness_scope\": \"Local dependency-free C11 reimplementation and simulation (not direct execution of dap-sdk binaries)\",\n"
        "  \"cpu\": \"AMD Ryzen Threadripper 7960X 24C/48T (single-thread C11 benchmark)\",\n"
        "  \"compiler\": \"Clang 22.0 (-O3 -std=c11, x86_64-pc-windows-msvc)\",\n"
        "  \"trials\": %d,\n"
        "  \"ring_params\": { \"n\": %d, \"q\": %d, \"k_pk\": %d, \"ext_deg\": %d, \"sf_w_c\": %d, \"sf_beta_w\": %d, \"mring_w_c\": %d, \"mring_beta_w\": %d },\n"
        "  \"spec_v1_gamma6\": {\n"
        "    \"honest_verify_ok\": %d,\n"
        "    \"pk_direct_recovery_0sig_gamma6\": %d,\n"
        "    \"two_sig_recovery_with_crd3_counter\": %d,\n"
        "    \"two_sig_recovery_if_leaf_reused_first_pair\": %d,\n"
        "    \"three_sig_recovery_if_leaf_reused\": %d,\n"
        "    \"acorn_alg4_public_only_accept\": %d,\n"
        "    \"full_alg3_zero_sk_forgery_accept\": %d,\n"
        "    \"single_sig_hots_signer_id\": %d,\n"
        "    \"secret_free_tag_cross_msg_linked\": %d,\n"
        "    \"alg5_coordinator_shamir_reconstruct\": %d,\n"
        "    \"two_sig_solve_gamma6_ms\": %.6f\n"
        "  },\n"
        "  \"crin_v2_d128_q3168257_model\": {\n"
        "    \"honest_verify_ok\": %d,\n"
        "    \"header_bound_override_accept_without_sk\": %d,\n"
        "    \"patched_bound_reject_override\": %d,\n"
        "    \"unbound_key_image_unlinkable_accept\": %d\n"
        "  },\n"
        "  \"mring_v1_full_reimpl\": {\n"
        "    \"honest_verify_n16_t1\": %d,\n"
        "    \"honest_verify_n64_t32\": %d,\n"
        "    \"single_ypk_deanonymized\": %d,\n"
        "    \"fold_seed_subset_recovered_n16_t8\": %d,\n"
        "    \"fold_seed_subset_recovered_n64_t32\": %d,\n"
        "    \"same_ring_tag_linked\": %d,\n"
        "    \"anon_wrapper_cross_ring_linked\": %d,\n"
        "    \"posthoc_corrupted_cb_accepted\": %d,\n"
        "    \"prover_arbitrary_cb_accepted\": %d,\n"
        "    \"seed_extract_n64_ms\": %.6f,\n"
        "    \"sign_n16_ms\": %.6f,\n"
        "    \"verify_n16_ms\": %.6f,\n"
        "    \"sign_n64_ms\": %.6f,\n"
        "    \"verify_n64_ms\": %.6f,\n"
        "    \"wire_bytes_N_8_16_32_64_128_256\": [%u, %u, %u, %u, %u, %u]\n"
        "  },\n"
        "  \"sf_chipmunkring_1row_profile\": {\n"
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
        TRIALS, CM_N, CM_Q, CM_K_PK, CM_EXT_DEG, CM_WC, CM_BETA_W, MRING_WC, MRING_BETA_W,
        r1.honest_verify_ok, r1.pk_direct_recovery_0sig_gamma6,
        r1.two_sig_recovery_with_crd3_counter, r1.two_sig_recovery_if_leaf_reused_first_pair,
        r1.three_sig_recovery_if_leaf_reused, r1.acorn_alg4_public_only_accept,
        r1.full_alg3_zero_sk_forgery_accept, r1.single_sig_hots_signer_id,
        r1.secret_free_tag_cross_msg_linked, r1.alg5_coordinator_shamir_reconstruct,
        r1.two_sig_solve_gamma6_ms,
        r2.honest_verify_ok, r2.header_bound_override_accept_without_sk,
        r2.patched_bound_reject_override, r2.unbound_key_image_unlinkable_accept,
        r3.mring_honest_verify_n16_t1, r3.mring_honest_verify_n64_t32,
        r3.mring_single_ypk_deanonymized, r3.mring_fold_seed_subset_recovered_n16_t8,
        r3.mring_fold_seed_subset_recovered_n64_t32, r3.mring_same_ring_tag_linked,
        r3.mring_anon_wrapper_cross_ring_linked, r3.mring_posthoc_corrupted_cb_accepted,
        r3.mring_prover_arbitrary_cb_accepted, r3.seed_extract_n64_ms,
        r3.mring_sign_n16_ms, r3.mring_verify_n16_ms,
        r3.mring_sign_n64_ms, r3.mring_verify_n64_ms,
        r3.mring_wire_bytes[0], r3.mring_wire_bytes[1], r3.mring_wire_bytes[2],
        r3.mring_wire_bytes[3], r3.mring_wire_bytes[4], r3.mring_wire_bytes[5],
        r3.sf_honest_verify_n16_t1, r3.sf_honest_verify_n64_t32,
        r3.sf_ypk_match_rate_n16, r3.sf_fold_subset_recovered_n16_t8,
        r3.sf_fold_subset_recovered_n64_t32, r3.sf_cross_ring_tag_linked,
        r3.sf_corrupted_cb_rejected, r3.sf_forged_without_sk_accepted,
        r3.sf_sign_n16_ms, r3.sf_verify_n16_ms, r3.sf_sign_n64_ms, r3.sf_verify_n64_ms,
        r3.sf_wire_bytes[0], r3.sf_wire_bytes[1], r3.sf_wire_bytes[2],
        r3.sf_wire_bytes[3], r3.sf_wire_bytes[4], r3.sf_wire_bytes[5]);
    fclose(fp);
    printf("Wrote benchmark_results.json successfully.\n");
    return 0;
}
