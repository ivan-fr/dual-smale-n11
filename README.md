# Dual Smale Mean Value Conjecture — Degree 11 (Pure-Kernel Lean 4.36.0 Architecture)

Pure-kernel Lean 4.36.0 formalization of the **complete analytic & geometric proof architecture** for the Dual Smale Mean Value Conjecture at Degree `n = 11` (plus universal All-Degree `n ≥ 5` foundations), strictly audited on `[propext, Classical.choice, Quot.sound]` with zero `sorry`, zero `admit`, and zero `native_decide`.

## Verified Pure-Kernel Modules

1. **[`DualSmale11/Defs.lean`](lean/DualSmale11/Defs.lean)**: Core definitions and the all-degree (`n ≥ 2`) Fundamental Theorem of Algebra bridge (`exists_invCrits_representation`, `polyFromInvCrits_const_eval`).
2. **[`DualSmale11/ExactFactorization.lean`](lean/DualSmale11/ExactFactorization.lean)**:
   - Exact all-degree (`n ≥ 2`) order-`n` factorization integral: $n\,Q_j(1 + d) = (1 + d_j)\,C_n(d) + \Delta_{n,j}(d)$.
   - Elementary double-counting bound on $e_r(d) / \binom{m}{r}$ and AM-GM + polynomial-antiderivative bound on $\|\Delta_{n,j}(d)\|$.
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
