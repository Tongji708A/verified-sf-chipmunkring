# [Preliminary Work] A Preliminary Analysis of ChipmunkRing and Its Official C Implementations: Potential Issues and a Candidate Repair

> [!WARNING]
> **Status: unreviewed preliminary analysis.** This work has not been peer reviewed, and the original authors have not yet been contacted. The findings, threat models, and benchmark numbers below reflect our preliminary academic analysis; all C11 figures come from a standalone local C11 reimplementation and simulation rather than direct execution of compiled `dap-sdk` binaries, and the Lean 4.31.0 files verify simplified algebraic identities rather than full protocol reductions. Corrections from the original authors and the community are welcome via GitHub issues.

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**
> This repository contains **unreviewed preliminary academic research** provided strictly **"AS IS"** without warranty of any kind, express or implied, for non-commercial academic verification and educational reference only. All intellectual property, credit, trademarks, and rights in the analyzed external manuscript (*ChipmunkRing: A Practical Post-Quantum Ring Signature Scheme for Blockchain Applications*, Dmitrii A. Gerasimov, `arXiv:2510.09617v1`) and software implementation (`demlabs-cellframe/dap-sdk`, branch `feature/chipmunk-ring`, commit `61c964e4`) belong exclusively to their respective original authors.

---

## Overview

This repository archives companion preliminary artifacts for an independent review of the `ChipmunkRing` post-quantum ring-signature family over $R_q = \mathbb{Z}_q[X]/(X^{512}+1)$ ($q = 3{,}168{,}257$):

- **Revised Preliminary Manuscript (`6`-page IEEE double-column PDF)**: [`paper/main.pdf`](paper/main.pdf) ([`paper/main.tex`](paper/main.tex), [`paper/refs.bib`](paper/refs.bib))
- **Standalone C11 Reimplementation & Simulation Harness (`1,000` trials)**: [`experiments/sf_chipmunkring_eval.c`](experiments/sf_chipmunkring_eval.c), [`experiments/sf_math_ntt.h`](experiments/sf_math_ntt.h), [`experiments/benchmark_results.json`](experiments/benchmark_results.json), [`experiments/generate_figures.py`](experiments/generate_figures.py)
- **Simplified Lean 4.31.0 Algebraic Lemmas (`28` zero-`sorry` theorems)**: [`VerifiedSFChipmunkRing/`](VerifiedSFChipmunkRing/) and [`VerifiedSFChipmunkRing/Audit/Axioms.lean`](VerifiedSFChipmunkRing/Audit/Axioms.lean)

Our confirmed findings concern four wire-level verification and serialization defects in Cellframe's `feature/chipmunk-ring` C modules `CRIN/v2` (`chipmunk_ring.c`) and `MRNG/v1` (`chipmunk_mring.c`, `chipmunk_mring_fold.c`). The standalone `CLRS` module (`chipmunk_lrs.c`) is unaffected by these issues, and standalone `Chipmunk` HOTS (`chipmunk.h`, `chipmunk_hots.c`) already enforces a persisted one-time leaf counter (`CR-D3`).

---

## Claim Summary After Independent Second Review

| Claim | Status after second review | True scope |
|---|---|---|
| **ATK-1a** (`arXiv:2510.09617v1` Alg. 1 `0`-query NTT public-key inversion) | **REFUTED (Withdrawn)** | Base `Chipmunk` HOTS (`chipmunk.h`, `chipmunk_hots.c`) uses $\Gamma = 6$ Module-SIS compression $A \in R_q^{1 \times 6} \to R_q$ ($\|s_0\|_\infty \le 13, \|s_1\|_\infty \le 481$), which is underdetermined ($0/1000$ direct recovery). Our initial draft had substituted a $1 \times 1$ scalar $A \in R_q$. |
| **ATK-1b** (`arXiv:2510.09617v1` Eq. 4 two-signature linear HOTS key recovery) | **OVERSTATED (Narrowed)** | The original authors already documented full negacyclic splitting $1024 \mid (q-1)$ (`MRNG_M4_INVERTIBILITY.md`) and already blocked two-signature HOTS recovery via a persisted `leaf_index` counter (`CHIPMUNK_MAX_SIGNATURES = 1u`, `CR-D3` in `chipmunk.h`; $0/1000$ under `CR-D3`). Linear recovery ($0.276\,\mathrm{ms}$ across $\Gamma=6$ polynomials) applies only if a leaf is reused under the arXiv paper's stateless multi-query EUF-CMA claim (Theorem 1 / Section 4.7.1). |
| **ATK-1c** (`arXiv:2510.09617v1` public-only `AcornProof`, 1-sig signer ID, message-varying tag $I$, Alg. 5 Shamir reconstruction) | **OVERSTATED (Narrowed)** | Genuine specification/proof gaps exist in the retired `arXiv:2510.09617v1` pseudocode (`0` lines of `Acorn` remain in `dap-sdk`): `AcornProof` (Algorithm 4) takes zero secret inputs (leaving Theorem 3 unsupported, though Algorithm 3 line 245 still checks $\sigma_{\mathrm{chip}}$ and blocks zero-key full-signature forgery: $0/1000$), Algorithm 2 emits an unmasked HOTS signature identifying $\pi$ in 1 signature ($1000/1000$), $I = \mathrm{SHA3\text{-}256}(\mathit{rh}, M, c)$ varies across messages ($0/1000$ linked), and Algorithm 5 reconstructs the shared key in coordinator memory via Shamir interpolation (an insider coordinator trust boundary, not passive $32$-of-$64$ subset extraction). |
| **ATK-2a** (`dap-sdk` `CRIN/v2` unvalidated wire `l_hdr.rice_bound_z` zero-key outsider forgery) | **CONFIRMED** | In `chipmunk_ring.c` (lines `921` and `1002–1007`), `chipmunk_ring_verify` assigns `l_bound = l_hdr.rice_bound_z` without checking $\phi \cdot \eta = 88$ (`s_param_hash` omits `phi` and `rice_bound_z`). Exploiting the identity tail $pk = A s_{\mathrm{short}} + s_{\mathrm{tail}}$ with `rice_bound_z = floor(q'/2)` lets a zero-key outsider synthesize accepted signatures ($1000/1000$ in our local $d=128$ C11 simulation). Separate `CLRS` (`chipmunk_lrs.c`) is unaffected. |
| **ATK-2b** (`dap-sdk` `CRIN/v2` algebraically unchecked `l_hdr.key_image`) | **CONFIRMED** | In `chipmunk_ring.c` (lines `878–880` and `949–951`), `chipmunk_ring_verify` hashes `l_hdr.key_image` into Fiat–Shamir without checking $I = A_I s_{\mathrm{short}} + s_{\mathrm{tail}}$, allowing arbitrary per-signature tags against `chipmunk_ring_link` even when `rice_bound_z = 88` is pinned ($1000/1000$). |
| **ATK-3A** (`dap-sdk` `MRNG/v1` unblinded wire $Y_{pk}$ in $1$-of-$N$ mode) | **CONFIRMED** | `chipmunk_mring.c` (lines `589–595` and `789–790`) serializes $Y_{pk} = \sum_{i=0}^{N-1} b_i pk_i$ unblinded at wire offset `2972`. In $1$-of-$N$ mode (`chipmunk_ring_sign_anonymous`, $t=1$), $Y_{pk} = pk_\pi$ verbatim, exposing $\pi$ in $O(N)$ comparisons ($1000/1000$). |
| **ATK-3B** (`dap-sdk` `MRNG/v1` on-wire `fold_opening_seed` exact $t$-of-$N$ subset recovery) | **CONFIRMED** | `chipmunk_mring_fold.c` (lines `840–852` and `1088`) serializes raw $32$-byte `fold_opening_seed` at offset `4380` alongside plaintext `leaf_mask`. Any observer opens round-1 $(C_L[1], C_R[1])$ via `chipmunk_mring_vcom_open` and solves two $(N/2 \times N/2)$ linear systems over $\mathbb{F}_q$ on the $Y^0$ limb to recover all $N$ binary signer bits $b \in \{0,1\}^N$ ($1000/1000$ for $8$-of-$16$ and $32$-of-$64$, taking $1.44\,\mathrm{ms}$ end-to-end at $N=64$). |
| **ATK-4A** (`dap-sdk` `MRNG/v1` `ring_hash`-dependent `A_T` cross-ring linking) | **OVERSTATED (Narrowed)** | `chipmunk_mring_statement.h` (lines `267–271`) and `test_chipmunk_mring_statement_bind.c` (line `147`) intentionally specify `chipmunk_mring_derive_A_T` for per-$(\mathit{rh}, \mathit{ch})$ fixed-ring set linking ($1000/1000$ same-ring linked), and $\binom{k}{t}$ subset tags are inherent to subset-sum linking. The issue narrows strictly to an API mismatch when `chipmunk_ring_sign_anonymous` wraps `MRNG/v1` ($t=1$, empty `ctx`) across distinct per-transaction decoy sets ($0/1000$ cross-ring linked). |
| **ATK-4B** (`dap-sdk` `MRNG/v1` unopened $C_b$ and `vcom_open` binding) | **OVERSTATED (Narrowed)** | `s_mring_verify_core` (`chipmunk_mring.c` lines `909–975`) hashes $C_b$ into `fs_seed` — rejecting post-hoc wire edits of $C_b$ in $1000/1000$ trials — while never passing $C_b$ to `chipmunk_mring_fold_verify` (which also omits checking $\sigma(b^*)=b^*$). A key-holding signer can commit arbitrary $C'_b$ bytes before `fs_seed` ($1000/1000$ accepted, leaving $1408$ dead wire bytes), and `vcom_open` is equivocable on unrestricted mod-$q$ cross-terms. |
| **ATK-4C** (`chipmunk_mring_hardness.c` `3072`-vs-`512` MSIS dimension substitution) | **OVERSTATED (Narrowed)** | `chipmunk_mring_hardness.c` (lines `61, 87, 116, 143`) passes column count $n_{\mathrm{int}} = 3072$ in place of $1$-row equation rank $n_{\mathrm{eq}} = 512$. Simultaneous $2$-row $[A_{pk}; A_T]$ bind collision remains at $n_{\mathrm{eq}} = 1024$ (`BKZ-557`, $\approx 162$ bits), whereas $1$-row $A_{pk}$ collision at $\|\Delta z_x\|_2 \le 2^{20}$ (enabling witness/tag splitting) falls from the reported $3297$ bits to `BKZ-196` ($\approx 57$ core-SVP bits, a sub-$128$-bit parameter gap rather than a polynomial-time attack). |

---

## True Scope of the C11 Harness (`experiments/`)

Because `dap-sdk` builds inside a larger CMake/POSIX framework, [`experiments/sf_chipmunkring_eval.c`](experiments/sf_chipmunkring_eval.c) is a **standalone dependency-free C11 reimplementation and simulation** rather than an execution of compiled `dap-sdk` binaries:

1. **`spec_v1_gamma6`**: Evaluates Algorithms 2–5 of `arXiv:2510.09617v1` paired with actual $\Gamma = 6$ HOTS keys ($A \in R_q^{1 \times 6}$, $\|s_0\|_\infty \le 13$, $\|s_1\|_\infty \le 481$) and weight-$37$ sparse ternary $H(c)$, testing both `CR-D3` single-use enforcement and hypothetical leaf reuse.
2. **`crin_v2_d128_q3168257_model`**: Implements `chipmunk_ring_verify`'s Golomb–Rice header-bound check, AOS challenge ring, and identity-tail equations at $(N=8, d=128, k=2, l=2, \eta=1, \phi=88)$ while substituting modulus $q = 3{,}168{,}257$ for `LOTRS_PARAMS_RING_OPT.q`.
3. **`mring_v1_full_reimpl`**: Implements the complete `MRNG/v1` signing, $D$-round $R_q[Y]/(Y^6+Y^3+1)$ folding, `vcom_commit`/`vcom_open`, bind rejection loop ($\beta_w = 13, w_c = 37, B_{\mathrm{resp}} = 2^{19}$), and passive wire `fold_opening_seed` subset extraction without SIMD vectorization (computing $a^{-1} \in R_q^\times$ per `vcom_open` call).
4. **`sf_chipmunkring_1row_profile`**: Evaluates our candidate repair (`SF-ChipmunkRing`: blinded $Y'_{pk}$, context-scoped $A_T$, checked base-ring BDLOP $C_b$, and dual-$\alpha \in (\mathbb{F}_{q^6}^\times)^2$ + $32 \times \gamma^{(m)} \in \mathbb{F}_q^\times$ mask-first binary proofs) in its drop-in $\kappa = 1$-row public-key and top-commitment profile ($85{,}692 + 76 N$ bytes; $88.4\,\mathrm{KiB}$ and $1.16\,\mathrm{ms}$ verify at $N=64$). Achieving $\ge 128$-bit Module-SIS binding against $1$-row kernel collisions at norm $2B < q$ requires widening $A_{pk}$ and $\mathbf{B}_{\mathrm{top}}$ to $\kappa = 3$ rows ($n_{\mathrm{eq}} = 1536$).

---

## True Scope of the Lean 4.31.0 Files (`VerifiedSFChipmunkRing/`)

All `28` public theorems in [`VerifiedSFChipmunkRing/`](VerifiedSFChipmunkRing/) compile with zero `sorry` under Lean `v4.31.0` + Mathlib `v4.31.0` (`-DwarningAsError=true`) and use only standard kernel axioms (`propext`, `Classical.choice`, `Quot.sound`), audited by [`VerifiedSFChipmunkRing/Audit/Axioms.lean`](VerifiedSFChipmunkRing/Audit/Axioms.lean).

**Important Scope Boundary.** These Lean files check **simplified abstract algebraic identities over commutative rings / integral domains and concrete natural-number inequalities** (such as $1024 \mid (3168257 - 1)$, $\mathrm{ord}_9(3168257) = 6$, $17^{32} > 2^{128}$, $2B < q$, additive mask bijectivity, quadratic expansion $(d + g b)(d + g b - g)$, and wire byte arithmetic). They do **not** mechanize full ROM/QROM cryptographic reductions, lattice hardness, or C source equivalence. Existing theorem names are preserved untouched for CI compatibility, with the following historical scope notes:

- `pk_noiseless_direct_inversion` (`NoiselessLinearAndAcornFalsification.lean`): proves $a^{-1}(a s_b) = s_b$ in a $1 \times 1$ commutative ring, corresponding to the **withdrawn** $1 \times 1$ model (`ATK-1a`) rather than $\Gamma = 6$ Module-SIS HOTS.
- `acorn_public_only_forgery_accepts` and `mring_unopened_Cb_accepts_arbitrary_replacement`: capture syntactic dependence on public/transcript arguments (`rfl`) rather than full Algorithm 3 HOTS verification or post-hoc `fs_seed` rejection.
- `mring_round1_linear_system_recovers_exact_signer_subset`: assumes a left-inverse solver hypothesis `∀ v, solveL (evalL v) = v` rather than proving random matrix invertibility over $\mathbb{F}_q$.
- `mring_threshold_coalition_multiplies_distinct_tags`: verifies exact binomial values $\binom{4}{3}=4$, $\binom{34}{32}=561$, and $\binom{64}{32}$ (`ATK-4A` subset-tag multiplicity was narrowed out of active vulnerability claims).
- In `SFChipmunkRingBlindedFoldAndSoundness.lean` (line 87 comment), $3168257 \bmod 9$ is $5$ (of multiplicative order $6$ mod $9$, as proved by `sf_cyclotomic_phi9_order6_and_130bit_soundness`), rather than $2$.

---

## Revision Note (December 2026 Second Review)

Relative to the initial December 2026 public draft:
1. **Withdrawn claim**: Removed `ATK-1a` ($0$-query $1 \times 1$ NTT public-key inversion) from active claims after verifying $\Gamma = 6$ Module-SIS HOTS keys in `chipmunk.h` and `chipmunk_hots.c`.
2. **Narrowed claims & author credit**: Credited the original authors' `CR-D3` one-time leaf counter, `M4.0a` splitting analysis, intentional per-$(\mathit{rh}, \mathit{ch})$ `MRNG/v1` set-linking, and unaffected `CLRS` engine; narrowed `ATK-1b/c` to retired arXiv specification gaps and narrowed `ATK-4A/B/C` to $1$-of-$N$ wrapper cross-ring scoping, signer-time unopened $C_b$ wire bytes, and $1$-row $A_{pk}$ split-witness MSIS estimation ($\approx 57$ bits vs. $162$ bits on $2$-row $[A_{pk}; A_T]$).
3. **Repaired C11 harness**: Replaced incomplete/self-comparison checks in `sf_chipmunkring_eval.c` with complete $\Gamma = 6$ HOTS + `Acorn` verification and end-to-end `MRNG/v1` signing, folding, `vcom_open`, and wire-seed extraction ($1.44\,\mathrm{ms}$ full open-plus-solve at $N=64$; $12.34\,\mathrm{ms}$ `MRNG/v1` $N=16$ verify), and explicitly noted the $\kappa = 3$-row MSIS requirement for `SF-ChipmunkRing`.
4. **Citation & scope cleanup**: Corrected C function/notation references (`s_mring_verify_core`, `chipmunk_mring_fold_verify`, `chipmunk_mring_derive_A_T`, `SHA3-256(Serialize(...))`, round-0 $\tilde{b} = (b, b \circ (b-1))$ with $c^2$, and $q \equiv 5 \pmod 9$) and documented exact C11 and Lean 4.31.0 scope boundaries.

---

## Build & Reproducibility

### 1. Verify Lean 4.31.0 Lemmas & Axiom Audit
```bash
lake build
lake env lean VerifiedSFChipmunkRing/Audit/Axioms.lean
```

### 2. Run the Standalone C11 Evaluation Suite & Regenerate Figures
```bat
cd experiments
build_c11.bat
python generate_figures.py
```

---

## Author

- **Hao Xu** — College of Electronic and Information Engineering, Tongji University (`hxu@tongji.edu.cn`)
