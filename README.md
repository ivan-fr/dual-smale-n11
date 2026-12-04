# Dual Smale Mean Value Conjecture — Degree $n = 11$

**Author:** Ivan Besevic (ESIEE-IT, France) — `ivan.besevic@edu.esiee-it.fr` — ORCID [0009-0004-4124-1465](https://orcid.org/0009-0004-4124-1465)

**Lean 4.36.0 Formalized Reduction + Independently Verified Exact/Interval Certificate Proof** of the **Dual Smale Mean Value Conjecture** for all complex polynomials `P : ℂ[X]` of degree $n = 11$, together with strict uniqueness of the extremal family $P_{11,c}(z) = \frac{1 - (1 - cz)^{11}}{11c}$.

## Explicit Trust Boundary

This proof architecture cleanly separates what is machine-checked inside Lean 4.36.0's pure kernel from the finite two-variable branch-and-bound certificate archive checked by our standalone read-only verifier:

1. **Verified inside Lean 4.36.0's pure kernel** (**11 modules, 52 audited theorems**, strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `admit`, zero `native_decide`):
   - Literal-polynomial FTA bridge, all-$n$ order-$n$ exact factorization, and **zero-box Stage 0** ($\delta = 1/5$ unit-disk ball).
   - Grace–Walsh–Szegő coincidence, recursive Schur–Cohn zero-freeness, Gauss–Lucas + exterior Laguerre polar Schur–Cohn–Fujiwara SOS positivity, weighted-$\beta$ box perturbation bounds, zero-trigonometry stereographic `PolarBox` geometry, and all 10 compositional `BoxNodeClosed` proof-tree rules (including Stage-0 corner witness extraction).
   - **Direct pure-kernel Lean 4 proofs of all 7 Stage-1 leaves** (`stage1b.bin` [1 leaf], `stage1d_q0.bin` [4 angular splits + 5 leaves], and `stage1d_q1.bin` [1 leaf]) across zero-Mathlib [`DualSmale11/Stage1Kernel.lean`](lean/DualSmale11/Stage1Kernel.lean) (`1.6 s`) and [`DualSmale11/Stage1Verified.lean`](lean/DualSmale11/Stage1Verified.lean) (`9.7 s`), yielding the top-level theorem `dual_smale_11_of_2048_tasks` whose **only remaining hypotheses** are the 2,048 exact two-variable task roots (`tasks/tid_0000.bin .. tasks/tid_2047.bin`).
2. **Independently verified by our standalone read-only exact `BigInt` + IEEE-754 outward-rounded interval verifier ([`verifier/`](verifier/))**:
   - Six small read-only Rust source files (`interval.rs`, `geometry.rs`, `gws_check.rs`, `sos_check.rs`, `tree_check.rs`, `main.rs`) with zero search or optimization dependencies and **zero ad-hoc floating-point epsilons**.
   - Uses sound IEEE-754 `next_down`/`next_up` outward-rounded real/complex intervals (`Iv`/`CIv`), certified Taylor `cos`/`sin` with Lagrange remainder bounds (zero `libm` trig), Rouché-certified exact `BigInt` Schur–Cohn (`schur_cohn_rouche_iv`), certified complex-ball Horner evaluation (`CertPoly`), strict exterior Laguerre pole checks (`norm_sq_iv(pole).lo >= 1.0`), and Sylvester/Rump outward-rounded interval Hermitian Cholesky (`d_i.lo > 0.0`).
   - Independently verified all **2,048** two-variable task proof trees (plus redundant re-checks of the 3 Stage-1 files), totaling **273,341,238 leaves** with **0 unclosed nodes**, in **16,855.75 s (4 h 40 m 56 s)** wall time against SHA-256 Merkle root `094907963fb8d61facac8a399a6447261ad753a62f9e61740350cd19fb642750`.

## Final Verified Certificate Summary (`DSM11V1` / `OrderingB`)

| Metric | Value |
|---|---|
| Format / Ordering | `DSM11V1` / `OrderingB` (`scale_i = 1,048,576`, `r_1b_i = 734,003` [0.70], `r_1d_i = 681,574` [0.65], `nr1=nt1=nr2=nt2=4`) |
| Lean 4 pure-kernel theorems | **52 audited theorems** across **11 modules** (`[propext, Classical.choice, Quot.sound]`, CI GREEN), discharging Stage 0, Stage 1b, Stage 1d (`q0` & `q1`), and all proof-tree rules |
| Certificate files | **2,051 / 2,051** (`stage1b.bin`, `stage1d_q0.bin`, `stage1d_q1.bin`, `tasks/tid_0000.bin` .. `tasks/tid_2047.bin`) |
| Total verified leaves | **273,341,238** (`229,423,415` GWS [83.93%] + `43,917,823` SOS [16.07%]) |
| Unclosed nodes | **0** |
| Sound interval verification wall time | **16,855.75 s** (`4 h 40 m 56 s`, zero ad-hoc epsilons, `0` unclosed — transcript in [`certs/verification_report.txt`](certs/verification_report.txt)) |
| Uncompressed archive size | **10,793,020,493 bytes** (10.05 GiB) |
| Zenodo archive (`dual-smale-n11-certs.tar.zst`) | **2.02 GiB** — DOI [**`10.5281/zenodo.24799213`**](https://doi.org/10.5281/zenodo.24799213) — SHA-256 `1e916cc5e4b9800021c13057f14b663ceab7d28624c6fe1d9777254716da3a5d` |
| Combined SHA-256 Merkle root (`DualSmale11/ManifestMerkleV1\0`) | `094907963fb8d61facac8a399a6447261ad753a62f9e61740350cd19fb642750` |

> The full binary certificate archive (`dual-smale-n11-certs.tar.zst`, 2.02 GiB compressed / 10.05 GiB uncompressed, 2,051 `.bin` files) is published on Zenodo under DOI [`10.5281/zenodo.24799213`](https://doi.org/10.5281/zenodo.24799213) (archive SHA-256 `1e916cc5e4b9800021c13057f14b663ceab7d28624c6fe1d9777254716da3a5d`); this GitHub repository tracks the full certificate manifest [`certs/manifest.json`](certs/manifest.json) with per-file byte sizes, leaf counts, SHA-256 digests, and the combined Merkle root.

## Verified Pure-Kernel Lean 4.36.0 Modules

All 11 modules in [`lean/DualSmale11/`](lean/DualSmale11/) compile cleanly inside the Lean 4.36.0 kernel and are continuously audited by GitHub Actions ([`.github/workflows/ci.yml`](.github/workflows/ci.yml)):

1. **[`DualSmale11/Defs.lean`](lean/DualSmale11/Defs.lean)**: Core definitions and the all-degree (`n ≥ 2`) Fundamental Theorem of Algebra bridge (`exists_invCrits_representation`, `polyFromInvCrits_const_eval`).
2. **[`DualSmale11/ExactFactorization.lean`](lean/DualSmale11/ExactFactorization.lean)**:
   - Exact all-degree (`n ≥ 2`) order-`n` factorization integral: $n\,Q_j(1 + d) = (1 + d_j)\,C_n(d) + \Delta_{n,j}(d)$.
   - Elementary double-counting bound on $e_r(d) / \binom{m}{r}$ and AM–GM + polynomial-antiderivative bound on $\|\Delta_{n,j}(d)\|$.
3. **[`DualSmale11/Stage0LocalBall.lean`](lean/DualSmale11/Stage0LocalBall.lean)** (**Zero-Box Stage 0**):
   - **All `n ≥ 5`**: uniform centered ball $\rho = 1/4$ (`all_n_centered_local_ball`, `all_n_stage0_centered_polynomial`).
   - **Degree `11` centered**: sharp relative radius $\rho = 9/25 = 0.36$ (`degree11_centered_local_ball`).
   - **Degree `11` Stage 0 unit disk (all 10 vars)**: $\delta = 1/5 = 0.20$ (`degree11_stage0_unit_disk_ball`, `degree11_stage0_unit_disk_polynomial`), doubling the classical $\delta = 1/10$ radius ($2^8 = 256\times$ corner volume reduction) and eliminating `stage0_outer`.
   - **Degree `11` unrestricted disk**: $\delta = 1/6$ (`degree11_unrestricted_disk_ball`, `degree11_stage0_unrestricted_polynomial`).
4. **[`DualSmale11/GraceWalshSzego.lean`](lean/DualSmale11/GraceWalshSzego.lean)**: Laguerre Polar Derivative Theorem + Grace–Walsh–Szegő Coincidence Theorem on the closed unit disk, any scaled disk `‖z‖ ≤ R`, and any shifted closed ball `‖z - a‖ ≤ R`.
5. **[`DualSmale11/SchurCohn.lean`](lean/DualSmale11/SchurCohn.lean)**: Minimum Modulus Principle, clopen homotopy zero-freeness, **arbitrary-degree recursive Schur–Cohn** (`schurCohn_zero_free`), **pure-kernel Fejér–Riesz Circle SOS** (`poly_gt_one_on_disk_of_schur_sos`), and **center-to-box homotopy transfer** (`poly_gt_one_of_center_and_perturbation`).
6. **[`DualSmale11/KVarGWS.lean`](lean/DualSmale11/KVarGWS.lean)**:
   - Exact all-`(n, k)` multiaffine representation of $n\,Q_i(u \mathbin{\Vert} z)$ and unified **complex-combination `k`-var GWS closure theorem** (`kvar_gws_combo_exceeds_one`, covering 0/1/2/3/4-var GWS uniformly), plus direct Schur–Cohn + SOS and center-to-box homotopy corollaries.
   - Three complete literal-polynomial (`P : ℂ[X]`) Degree-11 symmetry & Stage-0 (`δ = 1/5`) reductions (`dual_smale_11_reduce_to_outside_stage0`, `dual_smale_11_reduce_to_modulus_sorted`, `dual_smale_11_reduce_to_max_dist1`).
7. **[`DualSmale11/SchurFujiwaraSOS.lean`](lean/DualSmale11/SchurFujiwaraSOS.lean)**: Gauss–Lucas + Exterior Laguerre Polar Derivative (`|ζ| ≥ 1`) lifting to manifestly PSD Schur–Cohn–Fujiwara Hermitian forms (`schurFujiwaraForm_nonneg_of_roots_le_one`, `schurFujiwara_polarDeriv_nonneg`) and weighted Young–Cauchy–Schwarz box perturbation transfer (`kvar_polar_schur_sos_box_exceeds_one`).
8. **[`DualSmale11/PolarBox.lean`](lean/DualSmale11/PolarBox.lean)**: Zero-trigonometry stereographic polar box geometry (`PolarBox.mem_norm_sub_center_le`, `PolarBox.mem_dist_to_one_bounds`, `PolarBox.grid_cover`).
9. **[`DualSmale11/ProofTree.lean`](lean/DualSmale11/ProofTree.lean)**: Compositional proof-tree soundness semantics (`BoxNodeClosed.of_gws_combo`, `BoxNodeClosed.of_polar_schur_sos`, `BoxNodeClosed.of_rcut_drop`, `BoxNodeClosed.of_stage0_extract_to_orderingC`) and top-level end-to-end literal-polynomial assembly (`dual_smale_11_of_orderingC_polarCover`, `dual_smale_11_of_orderingB_polarCover`).
10. **[`DualSmale11/Stage1Kernel.lean`](lean/DualSmale11/Stage1Kernel.lean)**: Zero-Mathlib computable GMP integer certificate checker discharging all 18 factored-homotopy and Fejér–Riesz Stage-1 boolean checks via `by decide +kernel` (`1.6 s`).
11. **[`DualSmale11/Stage1Verified.lean`](lean/DualSmale11/Stage1Verified.lean)**: Pure-kernel soundness bridge discharging `stage1b.bin` (`stage1b_closed`), `stage1d_q0.bin` (`stage1d_q0_closed`, 4 `of_splitT` splits + 5 leaves), and `stage1d_q1.bin` (`stage1d_q1_closed`, 1 leaf), plus exact reduction to the 2,048 two-variable tasks (`stage1d_q0_of_tasks`, `stage1d_q1_of_tasks`, **`dual_smale_11_of_2048_tasks`**) (`9.7 s`).

## Reproducing the Verification

### 1. Pure-Kernel Lean 4.36.0 Proof & Axiom Audit

```bash
cd lean
lake exe cache get
lake build DualSmale11
lake env lean check_axioms.lean
```

### 2. Independent Exact `BigInt` + Outward-Rounded Interval Verification (`verifier/`)

Download and extract `dual-smale-n11-certs.tar.zst` from Zenodo (DOI [`10.5281/zenodo.24799213`](https://doi.org/10.5281/zenodo.24799213)) into `<certs_dir>` (containing `manifest.json`, `stage1b.bin`, `stage1d_q0.bin`, `stage1d_q1.bin`, and `tasks/tid_0000.bin..tid_2047.bin`), then run the minimal standalone read-only verifier:

```bash
cd verifier
cargo run --release -- dir <certs_dir>
```

To verify a single certificate file:

```bash
cd verifier
cargo run --release -- file <certs_dir>/stage1b.bin
```

The verifier independently checks every tree opcode, gap-free Ordering B domain partition, Rouché-certified exact `BigInt` Schur–Cohn + certified Horner/Taylor GWS leaf, manifestly-PSD Laguerre-polar Schur–Cohn–Fujiwara SOS leaf + Sylvester/Rump outward-rounded interval Cholesky + weighted-$\beta$ box perturbation margin (with zero ad-hoc floating-point epsilons), per-file SHA-256 digest against [`certs/manifest.json`](certs/manifest.json), and the combined SHA-256 Merkle root `094907963fb8d61facac8a399a6447261ad753a62f9e61740350cd19fb642750`.

## Paper

- **PDF:** [`paper/main.pdf`](paper/main.pdf)
- **LaTeX source:** [`paper/main.tex`](paper/main.tex)

## License

MIT License.
