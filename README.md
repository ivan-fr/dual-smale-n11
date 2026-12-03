# Dual Smale Mean Value Conjecture — Degree $n = 11$

**Author:** Ivan Besevic (ESIEE-IT, France) — `ivan.besevic@edu.esiee-it.fr` — ORCID [0009-0004-4124-1465](https://orcid.org/0009-0004-4124-1465)

Complete proof of the **Dual Smale Mean Value Conjecture** for all complex polynomials `P : ℂ[X]` of degree $n = 11$, together with strict uniqueness of the extremal family $P_{11,c}(z) = \frac{1 - (1 - cz)^{11}}{11c}$.

The proof pairs a **46-theorem pure-kernel Lean 4.36.0 formalization** (strictly audited on `[propext, Classical.choice, Quot.sound]` with zero `sorry`, zero `admit`, and zero `native_decide`) with a deterministic, independently re-verified zero-trust binary certificate archive (`DSM11V1`, Ordering B) checked end-to-end by a minimal standalone read-only Rust verifier ([`verifier/`](verifier/)).

## Final Verified Certificate Summary (`DSM11V1` / `OrderingB`)

| Metric | Value |
|---|---|
| Format / Ordering | `DSM11V1` / `OrderingB` (`scale_i = 1,048,576`, `r_1b_i = 734,003` [0.70], `r_1d_i = 681,574` [0.65], `nr1=nt1=nr2=nt2=4`) |
| Certificate files | **2,051 / 2,051** (`stage1b.bin`, `stage1d_q0.bin`, `stage1d_q1.bin`, `tasks/tid_0000.bin` .. `tasks/tid_2047.bin`) |
| Total verified leaves | **273,341,238** (`229,423,415` GWS [83.93%] + `43,917,823` SOS [16.07%]) |
| Unclosed nodes | **0** |
| Total uncompressed size | **10,793,020,493 bytes** (10.05 GiB) |
| Combined SHA-256 Merkle root (`DualSmale11/ManifestMerkleV1\0`) | `094907963fb8d61facac8a399a6447261ad753a62f9e61740350cd19fb642750` |
| Independent verification time | 3h 13m on 10-core Apple Silicon (`dual-smale-n11-verifier`, 2,051/2,051 files PASS) |
| Lean 4 pure-kernel theorems | **46 audited theorems** across 9 modules (`[propext, Classical.choice, Quot.sound]`) |

> The full 10.05 GiB binary certificate archive (2,051 `.bin` files) is hosted on Zenodo (link updated upon archival publication); this GitHub repository tracks the full certificate manifest [`certs/manifest.json`](certs/manifest.json) with per-file byte sizes, leaf counts, SHA-256 digests, and the combined Merkle root.

## Verified Pure-Kernel Lean 4.36.0 Modules

All 9 modules in [`lean/DualSmale11/`](lean/DualSmale11/) compile cleanly inside the Lean 4.36.0 kernel and are continuously audited by GitHub Actions ([`.github/workflows/ci.yml`](.github/workflows/ci.yml)):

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
8. **[`DualSmale11/PolarBox.lean`](lean/DualSmale11/PolarBox.lean)**: Zero-trigonometry stereographic polar box geometry (`PolarBox.mem_norm_sub_center_le`, `PolarBox.mem_dist_to_one_bounds`, `PolarBox.grid_cover`) and exact radial cut / drop-dimension descent (`radial_cut_or_drop_desc`).
9. **[`DualSmale11/ProofTree.lean`](lean/DualSmale11/ProofTree.lean)**: Compositional proof-tree soundness semantics (`BoxNodeClosed.of_gws_combo`, `BoxNodeClosed.of_polar_schur_sos`, `BoxNodeClosed.of_rcut_drop`, `BoxNodeClosed.of_stage0_extract_to_orderingC`) and top-level end-to-end literal-polynomial assembly (`dual_smale_11_of_orderingC_polarCover`, `dual_smale_11_of_orderingB_polarCover`).

## Reproducing the Verification

### 1. Pure-Kernel Lean 4.36.0 Proof & Axiom Audit

```bash
cd lean
lake exe cache get
lake build DualSmale11
lake env lean check_axioms.lean
```

### 2. Independent Zero-Trust Certificate Verification (`verifier/`)

Download and extract the `DSM11V1` certificate archive from Zenodo into `<certs_dir>` (containing `manifest.json`, `stage1b.bin`, `stage1d_q0.bin`, `stage1d_q1.bin`, and `tasks/tid_0000.bin..tid_2047.bin`), then run the minimal standalone read-only verifier:

```bash
cd verifier
cargo run --release -- dir <certs_dir>
```

To verify a single certificate file:

```bash
cd verifier
cargo run --release -- file <certs_dir>/stage1b.bin
```

The verifier independently checks every tree opcode, gap-free Ordering B domain partition, exact `BigInt` Schur–Cohn GWS leaf, manifestly-PSD Laguerre-polar Schur–Cohn–Fujiwara SOS leaf + strict Cholesky + weighted-$\beta$ box perturbation margin, per-file SHA-256 digest against [`certs/manifest.json`](certs/manifest.json), and the combined SHA-256 Merkle root `094907963fb8d61facac8a399a6447261ad753a62f9e61740350cd19fb642750`.

## Paper

- **PDF:** [`paper/main.pdf`](paper/main.pdf)
- **LaTeX source:** [`paper/main.tex`](paper/main.tex)

## License

MIT License.
