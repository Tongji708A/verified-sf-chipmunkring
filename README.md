# [Preliminary Work] Verified SF-ChipmunkRing: Three-Generation Cryptanalysis & Blinded Mask-First Repair of ChipmunkRing (`arXiv:2510.09617v1` & Cellframe `dap-sdk` `CRIN/v2` / `MRNG/v1`)

> [!WARNING]
> **Status: unreviewed preliminary analysis.** This work has not been peer reviewed, and the original authors have not yet been contacted. The findings, attack models, and benchmark figures may contain errors or overstatements; the C11 baselines are mostly our own reimplementation of the original scheme, and the Lean proofs cover simplified algebraic models, not the full protocol. Corrections from the original authors and the community are welcome via GitHub issues.


> [!NOTE]
> **Preliminary Work, Disclaimer & Original Authors' Rights Notice**
> This repository contains **preliminary academic research (`Preliminary Working Draft`, not yet peer-reviewed)** provided strictly **"AS IS"** without warranty of any kind, express or implied, for non-commercial academic verification and educational reference only. All intellectual property, credit, trademarks, and rights in the analyzed external paper (*ChipmunkRing: A Practical Post-Quantum Ring Signature Scheme for Blockchain Applications*, Dmitrii A. Gerasimov, `arXiv:2510.09617v1`) and software implementation (`demlabs-cellframe/dap-sdk`, branch `feature/chipmunk-ring`, commit `61c964e4`) belong exclusively to their respective original authors. This repository provides an independent algebraic audit, a preliminary repaired construction (`SF-ChipmunkRing`), reproducible C11 benchmarks, and machine-checked Lean 4.31.0 formalization proofs.

---

## Companion Preliminary Working Paper & Artifacts

- **Preliminary Manuscript (`5`-page IEEE double-column PDF)**: [`paper/main.pdf`](paper/main.pdf) ([`paper/main.tex`](paper/main.tex), [`paper/refs.bib`](paper/refs.bib))
- **Native Dependency-Free C11 Evaluation Suite (`1,000` trials)**: [`experiments/sf_chipmunkring_eval.c`](experiments/sf_chipmunkring_eval.c), [`experiments/sf_math_ntt.h`](experiments/sf_math_ntt.h), [`experiments/benchmark_results.json`](experiments/benchmark_results.json)
- **Zero-`sorry` Lean 4.31.0 Formalization (`28` public theorems)**: [`VerifiedSFChipmunkRing/`](VerifiedSFChipmunkRing/) & [`VerifiedSFChipmunkRing/Audit/Axioms.lean`](VerifiedSFChipmunkRing/Audit/Axioms.lean)

---

## Problems Discovered Across All Three Generations & Our `SF-ChipmunkRing` Improvements

We audited both the published `ChipmunkRing` manuscript (`arXiv:2510.09617v1`) and all `150` C/Markdown files of Cellframe Network's public `dap-sdk` branch `feature/chipmunk-ring` (`commit 61c964e4`, implementing both `CRIN/v2` and `MRNG/v1` over $R_q = \mathbb{Z}_{3168257}[X]/(X^{512}+1)$):

| Generation & Component | Vulnerability Discovered (`1,000`-Trial C11 Result) | How `SF-ChipmunkRing` Repairs & Improves It |
|---|---|---|
| **Gen 1 — Paper (`arXiv:2510.09617v1`)** `Alg. 1` & `Eq. (4)` | $3168257 - 1 = 3094 \times 1024$ splits $X^{512}+1$ into $512$ linear factors; noiseless $v_b = A s_b$ allows $0$-query NTT inversion (`1000/1000`), and noiseless $\sigma_{\mathrm{chip}} = s_0 H(c) + s_1$ yields `2`-signature $(s_0, s_1)$ extraction even on LWE-patched keys in **`0.081 ms`** (`1000/1000`, falsifying Theorem 1). | Uses bounded-uniform Fiat–Shamir with aborts ($B = 1.5 \times 10^6 < (q-1)/2$, $2B < q$) and Module-SIS/Module-LWE structured keys & commitments (`0/1000` key recovery). |
| **Gen 1 — Paper (`arXiv:2510.09617v1`)** `Eq. (5)`, `Theorems 2/3/5`, `Alg. 5` | `AcornProof` takes **zero secret inputs** (`1000/1000` zero-key forgery); $A_\pi \sigma_{\mathrm{chip}} = v_{0,\pi} H(c) + v_{1,\pi}$ identifies the signer from `1` signature (`1000/1000`); $I = \mathrm{SHA3}(\mathit{rh}, M, c)$ fails cross-message linking (`0/1000`); `Alg. 5` reveals master key $3f(1)-3f(2)+f(3)=s_0$ to the coordinator (`1000/1000`). | Replaces `AcornProof` and coordinator Shamir reconstruction with zero-knowledge mask-first binary/threshold BDLOP proofs and witness-bound tags $T = A_T X$. |
| **Gen 2 — `dap-sdk` `CRIN/v2`** (`chipmunk_ring.c` lines `921, 1002–1007`) | Verifier assigns `l_bound = l_hdr.rice_bound_z` from the **untrusted wire header** without checking $\phi \cdot \eta = 88$; setting `rice_bound_z = (q-1)/2` and `rice_k_z = 20` gives **`1000/1000` zero-key universal forgery**. Also `l_hdr.key_image` is never verified against $A_I s_{\mathrm{short}} + s_{\mathrm{tail}}$ (**`1000/1000` double-spend bypass**). | Hard-pins all six response norm bounds inside the verifier ($B_d - 17$, $B - 544$, $B - 19t$, $B - 38$, $B - 34$) and couples $(M_{pk}, M_T)$ to bind $T = A_T X$ (`0/1000` forgery). |
| **Gen 3 — `dap-sdk` `MRNG/v1`** (`chipmunk_mring.c` offset `2972` & `chipmunk_mring_fold.c` offset `4380`) | **Leak 3A**: serializes unblinded $Y_{pk} = \sum_{i \in S} pk_i$ on wire (`Y_pk == pk_π` in `1`-of-$N$, **`1000/1000` signer ID**). **Leak 3B**: serializes raw $32$-byte `fold_opening_seed` and `leaf_mask` $\omega$ on wire; opening round-1 $(C_L[1], C_R[1])$ solves two $(N/2 \times N/2)$ $\mathbb{F}_q$ linear systems to recover **all $N$ binary signer bits** even for $32$-of-$64$ ($\binom{64}{32} = 1.83 \times 10^{18}$) in **`0.059 ms`** (`1000/1000`). | Blinds $Y'_{pk} = \sum b_i pk_i + A_{pk} r_X$ with coupled $(z_X, z_r, z_{\mathrm{ip},r})$ responses and eliminates `fold_opening_seed` / `leaf_mask` entirely via dual-$\alpha \in (\mathbb{F}_{q^6}^\times)^2$ + $32 \times \gamma^{(m)} \in \mathbb{F}_q^\times$ mask-first proofs (`0/1000` ID & `0/1000` subset recovery). |
| **Gen 3 — `dap-sdk` `MRNG/v1`** (`A_T`, `C_b`, and `chipmunk_mring_hardness.c`) | **ATK-4A**: `ring_hash`-dependent $A_T$ lets signers evade cross-ring link detection (`1000/1000`). **ATK-4B**: $C_b$ is never opened or passed to `fold_verify` (`1000/1000` bogus $C'_b$ accepted). **ATK-4C**: G1 estimator plugs $3072$ columns for $512$ $\mathbb{Z}_q$-equations, inflating `57–62`-bit $1$-row MSIS security to `734–3297` phantom bits. | Derives $A_T$ strictly from `ctx_hash` (`1000/1000` cross-ring linked), explicitly reconstructs $C_d = \mathsf{BDLOP}(\sum z_b, z_{rb}) - (\sum \gamma) C_b$ (`1000/1000` tampered $C_b$ rejected), compresses wire size to **`88.4 KiB @ N=64` (`-40.3%` vs `MRNG/v1`)**, and verifies in **`0.859 ms` (`1`-of-`16`) / `1.301 ms` (`32`-of-`64`)**. |

---

## What We Accomplished (`28` Zero-`sorry` Lean 4.31.0 Theorems)

All `28` public theorems compile cleanly under Lean `v4.31.0` + Mathlib `v4.31.0` with `-DwarningAsError=true` and depend exclusively on standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`), audited by [`VerifiedSFChipmunkRing/Audit/Axioms.lean`](VerifiedSFChipmunkRing/Audit/Axioms.lean).

| Module | Public Theorem | Verified Mathematical / Security Statement |
|---|---|---|
| `NoiselessLinearAndAcornFalsification` | `pk_noiseless_direct_inversion` | $0$-query secret recovery $(a^{-1} v_0, a^{-1} v_1) = (s_0, s_1)$ on noiseless Algorithm 1 keys |
| `NoiselessLinearAndAcornFalsification` | `two_signature_linear_key_recovery` | $2$-signature exact $(s_0, s_1)$ extraction from $\sigma_k = s_0 h_k + s_1$ even under LWE-patched keys |
| `NoiselessLinearAndAcornFalsification` | `chipmunk_modulus_full_splitting_congruence` | $3168257 = 3094 \times 1024 + 1 \land (3168257 - 1) \bmod 1024 = 0$ (full $512$-slot negacyclic splitting) |
| `NoiselessLinearAndAcornFalsification` | `acorn_public_only_forgery_accepts` | Public-only `AcornProof` witness admits universal zero-key forgery (falsifying Theorem 3) |
| `NoiselessLinearAndAcornFalsification` | `single_signature_exact_signer_identification` | Zero linear residual $a \sigma - (v_0 h + v_1) = 0$ separates real signer from decoys in `1` signature |
| `NoiselessLinearAndAcornFalsification` | `secret_free_key_image_varies_with_message` | Secret-free key image $I(\mathit{rh}, M, c)$ fails cross-message linkability |
| `NoiselessLinearAndAcornFalsification` | `threshold_coordinator_lagrange_master_key_exposure` | Algorithm 5 Lagrange identity $3 f(1) - 3 f(2) + f(3) = s_0$ exposes master key to coordinator |
| `CRINHeaderBoundAndKeyImageFalsification` | `crin_unvalidated_header_bound_zero_key_forgery` | Zero-key tail forgery $(z_{\mathrm{short}}=0, z_{\mathrm{tail}}=c \cdot pk)$ passes Schnorr check when header bound is unvalidated |
| `CRINHeaderBoundAndKeyImageFalsification` | `crin_pinned_bound_blocks_full_modulus_override` | Pinned bound $\phi \cdot \eta = 88$ strictly rejects wire override $(q-1)/2 = 1584128$ |
| `CRINHeaderBoundAndKeyImageFalsification` | `crin_unbound_key_image_double_spend_acceptance` | Unverified `key_image` allows valid signatures with $I_1 \neq I_2$ by the same signer |
| `CRINHeaderBoundAndKeyImageFalsification` | `crin_coupled_schnorr_witness_extraction` | Coupled $(M_{pk}, M_T)$ equations extract common witness difference $z_1 - z_2$ |
| `CRINHeaderBoundAndKeyImageFalsification` | `crin_unique_short_witness_enforces_canonical_tag` | MSIS short-witness uniqueness enforces unique canonical link tag |
| `CRINHeaderBoundAndKeyImageFalsification` | `rice_k20_covers_centered_chipmunk_modulus` | Golomb–Rice parameter $k = 20$ covers $(3168257 - 1)/2 \le 2 \cdot 2^{20} - 1$ |
| `CRINHeaderBoundAndKeyImageFalsification` | `sf_mask_bound_wrap_free_modulo_q` | $B = 1500000 < (q-1)/2$ and $2B < q$ guarantee wrap-free wire encoding and integer extraction |
| `MRNGWireLeakageAndCrossRingEvasion` | `mring_single_signer_ypk_exposes_exact_public_key` | $\sum_{i} \mathbb{I}[i = \pi] \cdot pk_i = pk_\pi$ (Leak 3A `1`-of-$N$ wire public-key exposure) |
| `MRNGWireLeakageAndCrossRingEvasion` | `mring_leaf_mask_subtraction_recovers_folded_scalar` | Plaintext `leaf_mask` subtraction $(b_{\mathrm{final}} + \omega) - \omega = b_{\mathrm{final}}$ |
| `MRNGWireLeakageAndCrossRingEvasion` | `mring_vcom_seed_opening_recovers_cross_term` | Public `fold_opening_seed` and invertible $a$ open $a^{-1}(C_L - h_{\mathrm{part}}) = L$ |
| `MRNGWireLeakageAndCrossRingEvasion` | `mring_round1_linear_system_recovers_exact_signer_subset` | Left-invertible round-1 $\mathbb{F}_q$ blocks uniquely recover exact $(b_{\mathrm{low}}, b_{\mathrm{high}})$ (Leak 3B) |
| `MRNGWireLeakageAndCrossRingEvasion` | `mring_ring_bound_AT_evades_cross_ring_linking` | `ring_hash`-dependent $A_T$ yields $T_1 \neq T_2$ across distinct decoy rings |
| `MRNGWireLeakageAndCrossRingEvasion` | `mring_threshold_coalition_multiplies_distinct_tags` | Exact binomial tag multiplicity $\binom{4}{3}=4$, $\binom{34}{32}=561$, and $\binom{64}{32}=1832624140942590534$ |
| `MRNGWireLeakageAndCrossRingEvasion` | `mring_unopened_Cb_accepts_arbitrary_replacement` | Unopened $C_b$ absorbed only into `fs_seed` accepts arbitrary replacement $C'_b \neq C_b$ |
| `SFChipmunkRingBlindedFoldAndSoundness` | `sf_blinded_ypk_hiding_bijection` | Bijection $\mathit{mask} \mapsto Y_{pk} + \mathit{mask}$ hides aggregate signer key sum |
| `SFChipmunkRingBlindedFoldAndSoundness` | `sf_coupled_blind_key_and_tag_completeness` | Coupled $(z_X, z_r)$ verifies blinded $Y'_{pk}$ and unblinded tag $T = A_T X$ simultaneously |
| `SFChipmunkRingBlindedFoldAndSoundness` | `sf_ctx_only_AT_enforces_cross_ring_tag_invariance` | Context-only $A_T$ enforces $T(\mathcal{R}_1, \mathit{ch}, X) = T(\mathcal{R}_2, \mathit{ch}, X)$ across all decoy sets |
| `SFChipmunkRingBlindedFoldAndSoundness` | `sf_checked_bdlop_Cb_completeness_and_tamper_detection` | Reconstructed $C_d$ verifies honest $C_b$ and rejects any $C_b + \delta$ with $g \cdot \delta \neq 0$ |
| `SFChipmunkRingBlindedFoldAndSoundness` | `sf_mask_first_quadratic_binary_identity` | $(d + g b)(d + g b - g) = g^2 b(b-1) + g(2b-1)d + d^2$ and $b(b-1)=0 \leftrightarrow (b=0 \lor b=1)$ |
| `SFChipmunkRingBlindedFoldAndSoundness` | `sf_cyclotomic_phi9_order6_and_130bit_soundness` | $\mathrm{ord}_9(3168257) = 6$ ($\Phi_9$ irreducibility), $17^{32} > 2^{128}$ ($130.8$-bit soundness), and dual-$\alpha$ bound |
| `SFChipmunkRingBlindedFoldAndSoundness` | `sf_wire_compression_strictly_beats_mring_and_paper` | $85692 + 76 N$ strictly beats `MRNG/v1` across $N \in \{8..256\}$ and compresses Paper & `CRIN/v2` |

---

## Open Problems Encountered During Verification & Our Solutions

1. **Open Problem 1 — Avoiding Extension-Ring BDLOP Bloat & $Y$-Folding Rejection Blowup over $\Phi_9(Y) = Y^6 + Y^3 + 1$**:
   - *Challenge*: Committing to quadratic cross-terms $Q_1^{(m)} \in \mathbb{F}_{q^6}$ via full extension-ring polynomials in $(R_q^{(e)})^3$ wastes $511/512$ of every polynomial ($16{,}896\,\mathrm{B}$ per commitment) and inflates $\| \gamma \cdot r \|_\infty$ by a factor of $9\times$ when reducing $Y^6 \dots Y^{10} \bmod (Y^6 + Y^3 + 1)$, causing $>30{,}000\times$ abort overhead.
   - *Our Solution*: We decouple extension-field polynomial batching from commitment opening: dual batching challenges $(\alpha_1, \alpha_2) \in (\mathbb{F}_{q^6}^\times)^2$ compress non-binary root probability to $(255/(q^6-1))^2 = 2^{-243.16}$, while $K_{\mathrm{rep}} = 32$ short prime-field challenges $\gamma^{(m)} \in [-17, 17] \setminus \{0\} \subset \mathbb{F}_q^\times$ achieve $(2/34)^{32} = 17^{-32} = 2^{-130.80}$ soundness over pure base-ring $R_q$ BDLOP commitments with $12$-slot truncated bottom masks ($1{,}441\,\mathrm{B}$ each, saving $43.0\,\mathrm{KiB}$ and reducing signing aborts to $3.9$–$16.0$ tries).
2. **Open Problem 2 — Reconciling Aggregate Public-Key Hiding with Unblinded Link-Tag Soundness**:
   - *Challenge*: Blinding $Y'_{pk} = \sum b_i pk_i + A_{pk} r_X$ hides the active signer key(s), whereas the link tag $T = A_T X$ must omit $r_X$ to stay deterministic across sessions; an uncoupled proof would let a dishonest prover use inconsistent witnesses in $Y'_{pk}$ and $T$.
   - *Our Solution*: We couple three linear relations $(M_{pk}, M_T, M_{\mathrm{ip}})$ sharing $(z_X, z_r, z_{\mathrm{ip},r})$, proving simultaneously that $Y'_{pk} - A_{pk} r_X$ equals $\sum b_i pk_i$ under the committed binary vector $b$ and that $T = A_T X$ uses the exact unblinded witness $X$ (`sf_coupled_blind_key_and_tag_completeness`).
3. **Open Problem 3 — Eliminating Cross-Ring Double-Spend Evasion Without Removing Ring Binding**:
   - *Challenge*: Including `ring_hash` inside `DeriveAT` (`MRNG/v1` line `585`) breaks cross-ring linkability whenever a single decoy changes, while dropping `ring_hash` altogether would permit ring-substitution malleability.
   - *Our Solution*: We derive $A_T$ strictly from `("sf-AT-ctx-only-v1", ctx_hash)` (`sf_ctx_only_AT_enforces_cross_ring_tag_invariance`) while absorbing `ring_hash` at the root of the Fiat–Shamir transcript (`pre_alpha`).
4. **Open Problem 4 — Correcting Column-vs-Equation Dimension Substitution in Module-SIS Security Estimation**:
   - *Challenge*: `chipmunk_mring_hardness.c` plugs column count $n \cdot K_{PK} = 3072$ in place of $\mathbb{Z}_q$-equation rank $n_{\mathrm{eq}} = 512$ ($\det = q^{512}$), masking that $1$-row bind collisions fall at $\mathrm{BKZ}\text{-}196$ ($57$ bits).
   - *Our Solution*: We audit the exact $\det(\Lambda_q^\perp) = q^{\kappa n}$ root-Hermite threshold and specify the $\kappa = 3$-row profile ($n_{\mathrm{eq}} = 1536$, $\mathrm{BKZ}\text{-}788$ / $230$-bit core-SVP hardness even up to $\beta_2 < q$).

---

## Build & Reproducibility Instructions

### 1. Verify All `28` Lean 4.31.0 Theorems & Axiom Audit
```bash
lake build
lake env lean VerifiedSFChipmunkRing/Audit/Axioms.lean
```

### 2. Run the `1,000`-Trial Native C11 Evaluation Suite & Regenerate Figures
```bat
cd experiments
build_c11.bat
python generate_figures.py
```

---

## Author & Contact

- **Hao Xu** — College of Electronic and Information Engineering, Tongji University (`hxu@tongji.edu.cn`)
