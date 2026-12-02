/-
  DualSmale11/Stage0LocalBall.lean

  Zero-Box Quantitative Stage-0 Local Ball Theorems for the Dual Smale Mean Value Conjecture:

  1. Master All-`n` Weighted-`L^2` (`k = 1`) Quantitative Curvature Lower Bound:
       `μ * ∑_j ‖d_j‖^2 ≤ ∑_j ‖1 + d_j‖^2 * (‖n * Q_j(1 + d)‖^2 - 1)`
     for centered perturbations `∑_k d_k = 0` with `∀ k, ‖d_k‖ ≤ ρ`.

  2. Universal All-Degree (`n ≥ 5`) Centered Local Ball Theorem at uniform radius `ρ = 1 / 4`:
       For EVERY `n ≥ 5` and EVERY `w : Fin (n - 1) → ℂ` with mean `w̄ ≠ 0` and
       `∀ j, ‖w j - w̄‖ ≤ (1 / 4) * ‖w̄‖`,
       either `∃ j, 1 < ‖(n : ℂ) * dualSmaleQuotient n w j‖` or `∀ j, w j = w 0`.

  3. Sharp Degree-11 Centered Local Ball Theorem at radius `ρ = 9 / 25 = 0.36`.

  4. Degree-11 Unit-Disk Stage-0 Local Ball Theorem at radius `δ = 1 / 5 = 0.20` (ZERO boxes,
     all 10 critical points simultaneously):
       For EVERY `w : Fin 10 → ℂ` with `w 0 = 1`, `∀ j, ‖w j‖ ≤ 1`, and `∀ j, ‖w j - 1‖ ≤ 1 / 5`,
       either `∃ j, 1 < ‖(11 : ℂ) * dualSmaleQuotient 11 w j‖` or `∀ j, w j = 1`.

  5. Degree-11 Unrestricted Disk Local Ball Theorem at radius `δ = 1 / 6` (no `w 0 = 1`, no `‖w j‖ ≤ 1`).

  6. Literal `Polynomial ℂ` bridges (`degree11_stage0_unit_disk_polynomial`,
     `degree11_stage0_centered_polynomial`, `all_n_stage0_centered_polynomial`).
-/

import DualSmale11.ExactFactorization

open scoped BigOperators
open Polynomial Complex

namespace DualSmale11

/-! ### Part 1: Decomposition & Tail Bound for the Central Constant `C_n(d)` -/

/-- Geometric tail bound `∑ r ∈ Ico 4 n, ρ ^ (r - 2) ≤ ρ ^ 2 / (1 - ρ)` for `0 ≤ ρ < 1`. -/
private lemma sum_Ico_pow_sub_two_le {n : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∑ r ∈ Finset.Ico 4 n, ρ ^ (r - 2) ≤ ρ ^ 2 / (1 - ρ) := by
  have h1mρ : 0 < 1 - ρ := by linarith
  by_cases hn4 : n ≤ 4
  · have hemp : Finset.Ico 4 n = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity
  · have hshift : ∑ r ∈ Finset.Ico 4 n, ρ ^ (r - 2) =
        ρ ^ 2 * ∑ k ∈ Finset.range (n - 4), ρ ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun r _ => r - 4) ?_ ?_ ?_ ?_
      · intro r hr; simp only [Finset.mem_Ico, Finset.mem_range] at hr ⊢; omega
      · intro r₁ hr₁ r₂ hr₂ h
        simp only [Finset.mem_Ico] at hr₁ hr₂; omega
      · intro k hk; simp only [Finset.mem_range] at hk
        exact ⟨k + 4, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro r hr
        simp only [Finset.mem_Ico] at hr
        rw [← pow_add, show 2 + (r - 4) = r - 2 by omega]
    rw [hshift]
    have hgeom : (1 - ρ) * ∑ k ∈ Finset.range (n - 4), ρ ^ k = 1 - ρ ^ (n - 4) := by
      have h := geom_sum_mul ρ (n - 4)
      have hneg : (1 - ρ) * ∑ k ∈ Finset.range (n - 4), ρ ^ k =
          -((∑ k ∈ Finset.range (n - 4), ρ ^ k) * (ρ - 1)) := by ring
      rw [hneg, h]; ring
    have hsum_le : ∑ k ∈ Finset.range (n - 4), ρ ^ k ≤ 1 / (1 - ρ) := by
      rw [le_div_iff₀ h1mρ, mul_comm, hgeom]
      have : 0 ≤ ρ ^ (n - 4) := pow_nonneg hρ0 _
      linarith
    calc ρ ^ 2 * ∑ k ∈ Finset.range (n - 4), ρ ^ k
        ≤ ρ ^ 2 * (1 / (1 - ρ)) := mul_le_mul_of_nonneg_left hsum_le (sq_nonneg ρ)
      _ = ρ ^ 2 / (1 - ρ) := by ring

/-- Exact decomposition of `centralConst n d` for `n ≥ 4` and centered `d` (`∑ k, d k = 0`):
    `C_n(d) = 1 - (∑ k, (d k)^2) / ((n - 1) * (n - 2)) + T_C(d)`
    with `‖T_C(d)‖ ≤ (2 / ((n - 2) * (n - 3)) * ρ + ρ ^ 2 / (1 - ρ)) * (V / (n - 1))`. -/
theorem centralConst_decomp {n : ℕ} (hn : 4 ≤ n) (d : Fin (n - 1) → ℂ)
    (hsum : ∑ k : Fin (n - 1), d k = 0)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hd : ∀ k, ‖d k‖ ≤ ρ) :
    ∃ Tc : ℂ,
      centralConst n d =
        1 - (∑ k : Fin (n - 1), (d k) ^ 2) / (((n - 1 : ℕ) : ℂ) * ((n - 2 : ℕ) : ℂ)) + Tc ∧
      ‖Tc‖ ≤
        ((2 : ℝ) / (((n - 2 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ)) * ρ + ρ ^ 2 / (1 - ρ)) *
          ((∑ k : Fin (n - 1), ‖d k‖ ^ 2) / ((n - 1 : ℕ) : ℝ)) := by
  let m : ℕ := n - 1
  have hm3 : 3 ≤ m := by omega
  let Tc : ℂ :=
    ((-1 : ℂ) ^ 3 / (Nat.choose m 3 : ℂ)) * elemSym m d 3 +
    ∑ r ∈ Finset.Ico 4 n, ((-1 : ℂ) ^ r / (Nat.choose m r : ℂ)) * elemSym m d r
  refine ⟨Tc, ?_, ?_⟩
  · -- Exact splitting of `Finset.range n` into `0, 1, 2, 3` and `Ico 4 n`:
    unfold centralConst
    have hsplit : ∑ r ∈ Finset.range n, ((-1 : ℂ) ^ r / (Nat.choose m r : ℂ)) * elemSym m d r =
        (∑ r ∈ Finset.range 4, ((-1 : ℂ) ^ r / (Nat.choose m r : ℂ)) * elemSym m d r) +
        (∑ r ∈ Finset.Ico 4 n, ((-1 : ℂ) ^ r / (Nat.choose m r : ℂ)) * elemSym m d r) := by
      have hunion : Finset.range n = Finset.range 4 ∪ Finset.Ico 4 n := by
        ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range 4) (Finset.Ico 4 n) := by
        rw [Finset.disjoint_left]
        intro r hr1 hr2; simp only [Finset.mem_range, Finset.mem_Ico] at hr1 hr2; omega
      rw [hunion, Finset.sum_union hdisj]
    rw [hsplit]
    have hrange4 : ∑ r ∈ Finset.range 4, ((-1 : ℂ) ^ r / (Nat.choose m r : ℂ)) * elemSym m d r =
        (((-1 : ℂ) ^ 0 / (Nat.choose m 0 : ℂ)) * elemSym m d 0 +
         ((-1 : ℂ) ^ 1 / (Nat.choose m 1 : ℂ)) * elemSym m d 1 +
         ((-1 : ℂ) ^ 2 / (Nat.choose m 2 : ℂ)) * elemSym m d 2) +
        ((-1 : ℂ) ^ 3 / (Nat.choose m 3 : ℂ)) * elemSym m d 3 := by
      simp [Finset.sum_range_succ]
    rw [hrange4]
    have he0 : elemSym m d 0 = 1 := elemSym_zero_right m d
    have he1 : elemSym m d 1 = 0 := by rw [elemSym_one_right, hsum]
    have he2 : 2 * elemSym m d 2 = -(∑ k : Fin m, (d k) ^ 2) := by
      have h := two_mul_elemSym_two m d
      rw [hsum] at h; linear_combination h
    have hc2 : (Nat.choose m 2 : ℂ) * 2 = ((m : ℕ) : ℂ) * ((m - 1 : ℕ) : ℂ) := by
      have hnat : Nat.choose m 2 * 2 = m * (m - 1) := by
        rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self m).two_dvd]
      exact_mod_cast hnat
    have hm_ne : ((m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm1_ne : ((m - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hc2_ne : (Nat.choose m 2 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
    have hterm2 : ((-1 : ℂ) ^ 2 / (Nat.choose m 2 : ℂ)) * elemSym m d 2 =
        -(∑ k : Fin m, (d k) ^ 2) / (((m : ℕ) : ℂ) * ((m - 1 : ℕ) : ℂ)) := by
      have he2' : elemSym m d 2 = -(∑ k : Fin m, (d k) ^ 2) / 2 := by linear_combination he2 / 2
      rw [he2']
      field_simp [hc2_ne, hm_ne, hm1_ne]
      linear_combination (∑ k : Fin m, (d k) ^ 2) * hc2
    have hterm0 : ((-1 : ℂ) ^ 0 / (Nat.choose m 0 : ℂ)) * elemSym m d 0 = 1 := by
      rw [he0]; simp
    have hterm1 : ((-1 : ℂ) ^ 1 / (Nat.choose m 1 : ℂ)) * elemSym m d 1 = 0 := by
      rw [he1, mul_zero]
    have hm_eq : n - 2 = m - 1 := by omega
    rw [hterm0, hterm1, hterm2, hm_eq]
    dsimp only [Tc]
    ring
  · -- Norm bound on `Tc`:
    set V : ℝ := ∑ k : Fin m, ‖d k‖ ^ 2
    have hV_nn : 0 ≤ V := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
    have hm2_pos : (0 : ℝ) < ((m - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 2 by omega)
    -- Term `r = 3`:
    have hr3_le : ‖((-1 : ℂ) ^ 3 / (Nat.choose m 3 : ℂ)) * elemSym m d 3‖ ≤
        ((2 : ℝ) / (((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ)) * ρ) * (V / (m : ℝ)) := by
      rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast, one_div]
      have he3_eq : 3 * elemSym m d 3 = ∑ k : Fin m, (d k) ^ 3 :=
        three_mul_elemSym_three_of_sum_zero d hsum
      have he3_norm : 3 * ‖elemSym m d 3‖ ≤ ρ * V := by
        have h3 : ‖(3 : ℂ) * elemSym m d 3‖ = 3 * ‖elemSym m d 3‖ := by
          rw [norm_mul, Complex.norm_ofNat]
        rw [← h3, he3_eq]
        calc ‖∑ k : Fin m, (d k) ^ 3‖
            ≤ ∑ k : Fin m, ‖(d k) ^ 3‖ := norm_sum_le _ _
          _ = ∑ k : Fin m, ‖d k‖ * ‖d k‖ ^ 2 := by
              apply Finset.sum_congr rfl; intro k _; rw [norm_pow]; ring
          _ ≤ ∑ k : Fin m, ρ * ‖d k‖ ^ 2 :=
              Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right (hd k) (sq_nonneg _))
          _ = ρ * V := by rw [← Finset.mul_sum]
      have hc3_nat : 6 * Nat.choose m 3 = m * (m - 1) * (m - 2) := by
        have h1 := Nat.choose_mul_factorial_mul_factorial (show 3 ≤ m by omega)
        have hfac : Nat.factorial m = m * (m - 1) * (m - 2) * Nat.factorial (m - 3) := by
          have hm_eq3 : m = (m - 3) + 3 := by omega
          conv_lhs => rw [hm_eq3]
          simp only [Nat.factorial_succ]
          have ha : m - 3 + 3 = m := by omega
          have hb : m - 3 + 2 = m - 1 := by omega
          have hc : m - 3 + 1 = m - 2 := by omega
          rw [ha, hb, hc]; ring
        have hpos : 0 < Nat.factorial (m - 3) := Nat.factorial_pos _
        apply Nat.eq_of_mul_eq_mul_right hpos
        have h3fac : Nat.factorial 3 = 6 := by decide
        rw [h3fac] at h1
        calc 6 * Nat.choose m 3 * Nat.factorial (m - 3)
            = Nat.choose m 3 * 6 * Nat.factorial (m - 3) := by ring
          _ = Nat.factorial m := h1
          _ = m * (m - 1) * (m - 2) * Nat.factorial (m - 3) := hfac
      have hc3_real : (6 : ℝ) * (Nat.choose m 3 : ℝ) =
          (m : ℝ) * ((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ) := by
        exact_mod_cast hc3_nat
      have hc3_pos : (0 : ℝ) < (Nat.choose m 3 : ℝ) := by exact_mod_cast Nat.choose_pos hm3
      have htarget : (Nat.choose m 3 : ℝ)⁻¹ * ‖elemSym m d 3‖ =
          (2 : ℝ) * (3 * ‖elemSym m d 3‖) / ((m : ℝ) * ((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ)) := by
        rw [← hc3_real]; field_simp [ne_of_gt hc3_pos]; ring
      rw [htarget]
      have hden_pos : 0 < (m : ℝ) * ((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ) := by positivity
      calc (2 : ℝ) * (3 * ‖elemSym m d 3‖) / ((m : ℝ) * ((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ))
          ≤ (2 : ℝ) * (ρ * V) / ((m : ℝ) * ((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_right (by linarith) (le_of_lt hden_pos)
        _ = ((2 : ℝ) / (((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ)) * ρ) * (V / (m : ℝ)) := by
            field_simp [ne_of_gt hm_pos, ne_of_gt hm1_pos, ne_of_gt hm2_pos]
    -- Terms `r ≥ 4`:
    have hr4_le : ‖∑ r ∈ Finset.Ico 4 n, ((-1 : ℂ) ^ r / (Nat.choose m r : ℂ)) * elemSym m d r‖ ≤
        (ρ ^ 2 / (1 - ρ)) * (V / (m : ℝ)) := by
      calc ‖∑ r ∈ Finset.Ico 4 n, ((-1 : ℂ) ^ r / (Nat.choose m r : ℂ)) * elemSym m d r‖
          ≤ ∑ r ∈ Finset.Ico 4 n, ‖((-1 : ℂ) ^ r / (Nat.choose m r : ℂ)) * elemSym m d r‖ :=
            norm_sum_le _ _
        _ = ∑ r ∈ Finset.Ico 4 n, ‖elemSym m d r‖ / (Nat.choose m r : ℝ) := by
            apply Finset.sum_congr rfl; intro r _
            rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast, one_div,
                inv_mul_eq_div]
        _ ≤ ∑ r ∈ Finset.Ico 4 n, ρ ^ (r - 2) * (V / (m : ℝ)) := by
            apply Finset.sum_le_sum; intro r hr
            simp only [Finset.mem_Ico] at hr
            exact norm_elemSym_div_choose_le (by omega) (by omega) hρ0 d hd
        _ = (∑ r ∈ Finset.Ico 4 n, ρ ^ (r - 2)) * (V / (m : ℝ)) := by rw [← Finset.sum_mul]
        _ ≤ (ρ ^ 2 / (1 - ρ)) * (V / (m : ℝ)) :=
            mul_le_mul_of_nonneg_right (sum_Ico_pow_sub_two_le hρ0 hρ1) (div_nonneg hV_nn (le_of_lt hm_pos))
    have hm1_eq : n - 2 = m - 1 := by omega
    have hm2_eq : n - 3 = m - 2 := by omega
    rw [hm1_eq, hm2_eq]
    calc ‖Tc‖
        ≤ ‖((-1 : ℂ) ^ 3 / (Nat.choose m 3 : ℂ)) * elemSym m d 3‖ +
          ‖∑ r ∈ Finset.Ico 4 n, ((-1 : ℂ) ^ r / (Nat.choose m r : ℂ)) * elemSym m d r‖ := norm_add_le _ _
      _ ≤ ((2 : ℝ) / (((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ)) * ρ) * (V / (m : ℝ)) +
          (ρ ^ 2 / (1 - ρ)) * (V / (m : ℝ)) := add_le_add hr3_le hr4_le
      _ = ((2 : ℝ) / (((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ)) * ρ + ρ ^ 2 / (1 - ρ)) * (V / (m : ℝ)) := by ring

/-! ### Part 2: Master Weighted-`L^2` (`k = 1`) Quantitative Curvature Theorem -/

/-- Elementary completion-of-square inequality for `0 < t < 1`:
    `4 * t * x ^ 2 - (t / (1 - t)) * r ^ 2 ≤ (2 * x + r) ^ 2`. -/
private lemma sq_two_mul_add_ge {t : ℝ} (ht1 : t < 1) (x r : ℝ) :
    4 * t * x ^ 2 - (t / (1 - t)) * r ^ 2 ≤ (2 * x + r) ^ 2 := by
  have h1mt : 0 < 1 - t := by linarith
  have hid : (2 * x + r) ^ 2 - (4 * t * x ^ 2 - (t / (1 - t)) * r ^ 2) =
      (2 * (1 - t) * x + r) ^ 2 / (1 - t) := by
    field_simp [ne_of_gt h1mt]; ring
  have hnn : 0 ≤ (2 * (1 - t) * x + r) ^ 2 / (1 - t) := div_nonneg (sq_nonneg _) (le_of_lt h1mt)
  linarith

/-- **MASTER ALL-`n` WEIGHTED-`L^2` (`k = 1`) QUANTITATIVE CURVATURE THEOREM**:
    Under explicit rational bounds on `ρ, B0, t, αC, εD, μ`, for every centered `d : Fin (n - 1) → ℂ`
    with `∀ k, ‖d k‖ ≤ ρ`:
      `μ * ∑ j, ‖d j‖ ^ 2 ≤ ∑ j, ‖1 + d j‖ ^ 2 * (‖(n : ℂ) * dualSmaleQuotient n (fun k => 1 + d k) j‖ ^ 2 - 1)`. -/
theorem master_weighted_L2_centered_lower_bound {n : ℕ} (hn : 5 ≤ n)
    (d : Fin (n - 1) → ℂ) (hsum : ∑ k : Fin (n - 1), d k = 0)
    {ρ B0 t αC εD μ : ℝ}
    (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1) (hB0 : 1 < B0)
    (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hd : ∀ k, ‖d k‖ ≤ ρ)
    (hαC : (2 : ℝ) / (((n - 2 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ)) * ρ + ρ ^ 2 / (1 - ρ) ≤ αC)
    (hquad : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ((n - 1 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ) * (1 + s * (ρ / (1 - ρ))) ^ 2 +
        ((n - 1 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ) * s ^ 2 / (1 - ρ) ^ 2 -
        (1 : ℝ) / ((n - 2 : ℕ) : ℝ) * (1 - s) ^ 2 ≤
      ((1 - s) + s * B0) ^ 2)
    (hεD : ((ρ * B0) ^ n - ρ ^ n - (n : ℝ) * (ρ * B0 - ρ) * ρ ^ (n - 1)) /
      (((n - 1 : ℕ) : ℝ) * (ρ * B0 - ρ) ^ 2) ≤ εD)
    (hclb_nn : 0 ≤ 1 - ((2 : ℝ) / ((n - 2 : ℕ) : ℝ) + 2 * αC) * ρ ^ 2)
    (hμx : μ ≤
      1 + 4 * t * (1 - ((2 : ℝ) / ((n - 2 : ℕ) : ℝ) + 2 * αC) * ρ ^ 2) -
        ((2 : ℝ) / ((n - 2 : ℕ) : ℝ)) * (1 + 2 * ρ ^ 2) -
        (1 - ((2 : ℝ) / ((n - 2 : ℕ) : ℝ) + 2 * αC) * ρ ^ 2) * (t / (1 - t)) * ρ ^ 2 -
        2 * αC * (1 + 2 * ρ ^ 2) -
        2 * (1 + ((1 : ℝ) / ((n - 2 : ℕ) : ℝ) + αC) * ρ ^ 2) * (1 + ρ) ^ 3 * εD)
    (hμy : μ ≤
      1 + (2 : ℝ) / ((n - 2 : ℕ) : ℝ) -
        (1 - ((2 : ℝ) / ((n - 2 : ℕ) : ℝ) + 2 * αC) * ρ ^ 2) * (t / (1 - t)) * ρ ^ 2 -
        2 * αC * (1 + 2 * ρ ^ 2) -
        2 * (1 + ((1 : ℝ) / ((n - 2 : ℕ) : ℝ) + αC) * ρ ^ 2) * (1 + ρ) ^ 3 * εD) :
    μ * (∑ j : Fin (n - 1), ‖d j‖ ^ 2) ≤
      ∑ j : Fin (n - 1),
        ‖1 + d j‖ ^ 2 * (‖(n : ℂ) * dualSmaleQuotient n (fun k => 1 + d k) j‖ ^ 2 - 1) := by
  let m : ℕ := n - 1
  have hm4 : 4 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
  have hm2_eq : n - 2 = m - 1 := by omega
  set Sx : ℝ := ∑ j : Fin m, (d j).re ^ 2
  set Sy : ℝ := ∑ j : Fin m, (d j).im ^ 2
  set V : ℝ := ∑ j : Fin m, ‖d j‖ ^ 2
  set Q4 : ℝ := ∑ j : Fin m, (2 * (d j).re + ‖d j‖ ^ 2) ^ 2
  have hSx_nn : 0 ≤ Sx := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hSy_nn : 0 ≤ Sy := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hQ4_nn : 0 ≤ Q4 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hV_eq : V = Sx + Sy := by
    dsimp only [V, Sx, Sy]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hV_nn : 0 ≤ V := by linarith
  have hV_le : V ≤ (m : ℝ) * ρ ^ 2 := by
    calc V = ∑ j : Fin m, ‖d j‖ ^ 2 := rfl
      _ ≤ ∑ _j : Fin m, ρ ^ 2 :=
          Finset.sum_le_sum (fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hd j) 2)
      _ = (m : ℝ) * ρ ^ 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum_re : ∑ j : Fin m, (d j).re = 0 := by
    rw [← Complex.re_sum, hsum, Complex.zero_re]
  -- Exact identities for `∑ ‖1 + d j‖ ^ 2` and `∑ ‖1 + d j‖ ^ 4`:
  have hnorm2_term : ∀ j : Fin m, ‖1 + d j‖ ^ 2 = 1 + 2 * (d j).re + ‖d j‖ ^ 2 := by
    intro j
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, zero_add]
    ring
  have hsum_w2 : ∑ j : Fin m, ‖1 + d j‖ ^ 2 = (m : ℝ) + V := by
    simp_rw [hnorm2_term, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum, hsum_re, mul_zero, add_zero]
    rfl
  have hsum_w4 : ∑ j : Fin m, ‖1 + d j‖ ^ 4 = (m : ℝ) + 2 * V + Q4 := by
    have h4 : ∀ j : Fin m,
        ‖1 + d j‖ ^ 4 = 1 + 4 * (d j).re + 2 * ‖d j‖ ^ 2 + (2 * (d j).re + ‖d j‖ ^ 2) ^ 2 := by
      intro j
      have h2 := hnorm2_term j
      have hsq : ‖1 + d j‖ ^ 4 = (‖1 + d j‖ ^ 2) ^ 2 := by ring
      rw [hsq, h2]; ring
    simp_rw [h4, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum, hsum_re, mul_zero, add_zero]
    rfl
  -- Bounds on `C := centralConst n d`:
  set C : ℂ := centralConst n d
  rcases centralConst_decomp (by omega) d hsum (le_of_lt hρ_pos) hρ_lt hd with ⟨Tc, hC_eq, hTc_le⟩
  have hαC_nn : 0 ≤ αC := le_trans (by positivity) hαC
  have hTc_αC : ‖Tc‖ ≤ αC * (V / (m : ℝ)) :=
    le_trans hTc_le (mul_le_mul_of_nonneg_right hαC (div_nonneg hV_nn (le_of_lt hm_pos)))
  set S2 : ℂ := ∑ k : Fin m, (d k) ^ 2
  have hS2_re : S2.re = Sx - Sy := by
    dsimp only [S2, Sx, Sy]
    rw [Complex.re_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro k _
    simp [sq, Complex.mul_re]
  have hS2_norm : ‖S2‖ ≤ V := by
    calc ‖S2‖ ≤ ∑ k : Fin m, ‖(d k) ^ 2‖ := norm_sum_le _ _
      _ = V := by
          dsimp only [V]; apply Finset.sum_congr rfl; intro k _; rw [norm_pow]
  -- Upper bound on `‖C‖`:
  set C_ub : ℝ := 1 + ((1 : ℝ) / ((m - 1 : ℕ) : ℝ) + αC) * ρ ^ 2
  have hC_ub : ‖C‖ ≤ C_ub := by
    have hsub_eq : C = 1 + (-(S2 / ((m : ℂ) * ((m - 1 : ℕ) : ℂ))) + Tc) := by
      dsimp only [C]; rw [hC_eq, hm2_eq]; ring
    rw [hsub_eq]
    have hS2_div : ‖S2 / ((m : ℂ) * ((m - 1 : ℕ) : ℂ))‖ ≤ (1 / ((m - 1 : ℕ) : ℝ)) * (V / (m : ℝ)) := by
      rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
      calc ‖S2‖ / ((m : ℝ) * ((m - 1 : ℕ) : ℝ))
          ≤ V / ((m : ℝ) * ((m - 1 : ℕ) : ℝ)) := div_le_div_of_nonneg_right hS2_norm (by positivity)
        _ = (1 / ((m - 1 : ℕ) : ℝ)) * (V / (m : ℝ)) := by ring
    have hV_div : V / (m : ℝ) ≤ ρ ^ 2 := by
      rw [div_le_iff₀ hm_pos]; linarith
    calc ‖1 + (-(S2 / ((m : ℂ) * ((m - 1 : ℕ) : ℂ))) + Tc)‖
        ≤ ‖(1 : ℂ)‖ + ‖-(S2 / ((m : ℂ) * ((m - 1 : ℕ) : ℂ))) + Tc‖ := norm_add_le _ _
      _ ≤ 1 + (‖-(S2 / ((m : ℂ) * ((m - 1 : ℕ) : ℂ)))‖ + ‖Tc‖) := by
          rw [norm_one]; linarith [norm_add_le (-(S2 / ((m : ℂ) * ((m - 1 : ℕ) : ℂ)))) Tc]
      _ = 1 + (‖S2 / ((m : ℂ) * ((m - 1 : ℕ) : ℂ))‖ + ‖Tc‖) := by rw [norm_neg]
      _ ≤ 1 + ((1 / ((m - 1 : ℕ) : ℝ)) * (V / (m : ℝ)) + αC * (V / (m : ℝ))) := by linarith
      _ = 1 + (1 / ((m - 1 : ℕ) : ℝ) + αC) * (V / (m : ℝ)) := by ring
      _ ≤ 1 + (1 / ((m - 1 : ℕ) : ℝ) + αC) * ρ ^ 2 := by
          have hnn : 0 ≤ 1 / ((m - 1 : ℕ) : ℝ) + αC := by positivity
          nlinarith
  -- Lower bound on `‖C‖ ^ 2 - 1`:
  have hC_sq_lb :
      -(2 * (Sx - Sy) / ((m : ℝ) * ((m - 1 : ℕ) : ℝ))) - 2 * αC * (V / (m : ℝ)) ≤ ‖C‖ ^ 2 - 1 := by
    set Z : ℂ := -(S2 / ((m : ℂ) * ((m - 1 : ℕ) : ℂ))) + Tc
    have hCZ : C = 1 + Z := by dsimp only [C, Z]; rw [hC_eq, hm2_eq]; ring
    have hnormZ : ‖C‖ ^ 2 = 1 + 2 * Z.re + ‖Z‖ ^ 2 := by
      rw [hCZ]
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.one_re, Complex.one_im, zero_add]
      ring
    have hZ_re : Z.re = -((Sx - Sy) / ((m : ℝ) * ((m - 1 : ℕ) : ℝ))) + Tc.re := by
      dsimp only [Z]
      have hcast : ((m : ℂ) * ((m - 1 : ℕ) : ℂ)) = (((m : ℝ) * ((m - 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [Complex.add_re, Complex.neg_re, hcast, Complex.div_ofReal_re, hS2_re]
    have hTc_re : -‖Tc‖ ≤ Tc.re := by linarith [(abs_le.mp (Complex.abs_re_le_norm Tc)).1]
    have hZ_sq : 0 ≤ ‖Z‖ ^ 2 := sq_nonneg _
    have hdiv_eq : 2 * ((Sx - Sy) / ((m : ℝ) * ((m - 1 : ℕ) : ℝ))) =
        2 * (Sx - Sy) / ((m : ℝ) * ((m - 1 : ℕ) : ℝ)) := by ring
    linarith only [hnormZ, hZ_re, hTc_re, hTc_αC, hZ_sq, hdiv_eq]
  -- Pointwise lower bound `c_lb ≤ ‖C‖ ^ 2`:
  set c_lb : ℝ := 1 - ((2 : ℝ) / ((m - 1 : ℕ) : ℝ) + 2 * αC) * ρ ^ 2
  have hc_lb_nn : 0 ≤ c_lb := by rwa [hm2_eq] at hclb_nn
  have hC_sq_clb : c_lb ≤ ‖C‖ ^ 2 := by
    have hSx_Sy : Sx - Sy ≤ (m : ℝ) * ρ ^ 2 := by linarith
    have hterm1 : 2 * (Sx - Sy) / ((m : ℝ) * ((m - 1 : ℕ) : ℝ)) ≤
        (2 / ((m - 1 : ℕ) : ℝ)) * ρ ^ 2 := by
      calc 2 * (Sx - Sy) / ((m : ℝ) * ((m - 1 : ℕ) : ℝ))
          ≤ 2 * ((m : ℝ) * ρ ^ 2) / ((m : ℝ) * ((m - 1 : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = (2 / ((m - 1 : ℕ) : ℝ)) * ρ ^ 2 := by
            field_simp [ne_of_gt hm_pos, ne_of_gt hm1_pos]
    have hterm2 : 2 * αC * (V / (m : ℝ)) ≤ 2 * αC * ρ ^ 2 := by
      have hV_div : V / (m : ℝ) ≤ ρ ^ 2 := by rw [div_le_iff₀ hm_pos]; linarith only [hV_le]
      exact mul_le_mul_of_nonneg_left hV_div (by linarith only [hαC_nn])
    dsimp only [c_lb]
    linarith only [hC_sq_lb, hterm1, hterm2]
  -- Bound the residual error term `2 * ‖C‖ * ∑ ‖1 + d j‖ ^ 3 * ‖Δ_j‖`:
  have hres_sum :
      ∑ j : Fin m, 2 * ‖C‖ * ‖1 + d j‖ ^ 3 * ‖quotientResidual n d j‖ ≤
        2 * C_ub * (1 + ρ) ^ 3 * εD * V := by
    have hC_nn : 0 ≤ ‖C‖ := norm_nonneg C
    have hCub_nn : 0 ≤ C_ub := le_trans hC_nn hC_ub
    calc ∑ j : Fin m, 2 * ‖C‖ * ‖1 + d j‖ ^ 3 * ‖quotientResidual n d j‖
        ≤ ∑ j : Fin m, 2 * C_ub * (1 + ρ) ^ 3 * (‖d j‖ ^ 2 * εD) := by
          apply Finset.sum_le_sum; intro j _
          have hwj_le : ‖1 + d j‖ ≤ 1 + ρ := by
            calc ‖1 + d j‖ ≤ ‖(1 : ℂ)‖ + ‖d j‖ := norm_add_le _ _
              _ ≤ 1 + ρ := by rw [norm_one]; linarith [hd j]
          have hwj3_le : ‖1 + d j‖ ^ 3 ≤ (1 + ρ) ^ 3 :=
            pow_le_pow_left₀ (norm_nonneg _) hwj_le 3
          have hΔ_le : ‖quotientResidual n d j‖ ≤ ‖d j‖ ^ 2 * εD :=
            le_trans (norm_quotientResidual_le (by omega) d hsum j hρ_pos hρ_lt hB0 hd hquad)
              (mul_le_mul_of_nonneg_left hεD (sq_nonneg _))
          have h1 : 2 * ‖C‖ * ‖1 + d j‖ ^ 3 ≤ 2 * C_ub * (1 + ρ) ^ 3 := by
            have : ‖C‖ * ‖1 + d j‖ ^ 3 ≤ C_ub * (1 + ρ) ^ 3 :=
              mul_le_mul hC_ub hwj3_le (pow_nonneg (norm_nonneg _) 3) hCub_nn
            linarith
          have hΔ_nn : 0 ≤ ‖quotientResidual n d j‖ := norm_nonneg _
          have hpre_nn : 0 ≤ 2 * C_ub * (1 + ρ) ^ 3 := by positivity
          calc 2 * ‖C‖ * ‖1 + d j‖ ^ 3 * ‖quotientResidual n d j‖
              ≤ (2 * C_ub * (1 + ρ) ^ 3) * ‖quotientResidual n d j‖ :=
                mul_le_mul_of_nonneg_right h1 hΔ_nn
            _ ≤ (2 * C_ub * (1 + ρ) ^ 3) * (‖d j‖ ^ 2 * εD) :=
                mul_le_mul_of_nonneg_left hΔ_le hpre_nn
      _ = 2 * C_ub * (1 + ρ) ^ 3 * εD * V := by
          dsimp only [V]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
  -- Pointwise lower bound on the weighted `L^2` sum:
  have hmain_split :
      ‖C‖ ^ 2 * ((m : ℝ) + 2 * V + Q4) - ((m : ℝ) + V) -
        ∑ j : Fin m, 2 * ‖C‖ * ‖1 + d j‖ ^ 3 * ‖quotientResidual n d j‖ ≤
      ∑ j : Fin m, ‖1 + d j‖ ^ 2 * (‖(n : ℂ) * dualSmaleQuotient n (fun k => 1 + d k) j‖ ^ 2 - 1) := by
    have hpt : ∀ j : Fin m,
        ‖C‖ ^ 2 * ‖1 + d j‖ ^ 4 - ‖1 + d j‖ ^ 2 - 2 * ‖C‖ * ‖1 + d j‖ ^ 3 * ‖quotientResidual n d j‖ ≤
        ‖1 + d j‖ ^ 2 * (‖(n : ℂ) * dualSmaleQuotient n (fun k => 1 + d k) j‖ ^ 2 - 1) := by
      intro j
      set A : ℂ := (1 + d j) * C
      set Δ : ℂ := quotientResidual n d j
      have hQ_eq : (n : ℂ) * dualSmaleQuotient n (fun k => 1 + d k) j = A + Δ := by
        dsimp only [A, Δ, quotientResidual, C]; ring
      have hsq_exp : ‖A + Δ‖ ^ 2 = ‖A‖ ^ 2 + 2 * (starRingEnd ℂ A * Δ).re + ‖Δ‖ ^ 2 := by
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.conj_re, Complex.conj_im]
        ring
      have hcross : -(‖A‖ * ‖Δ‖) ≤ (starRingEnd ℂ A * Δ).re := by
        have h1 := (abs_le.mp (Complex.abs_re_le_norm (starRingEnd ℂ A * Δ))).1
        rw [norm_mul, Complex.norm_conj] at h1
        exact h1
      have hA_norm : ‖A‖ = ‖1 + d j‖ * ‖C‖ := norm_mul _ _
      have hQ_lb : ‖1 + d j‖ ^ 2 * ‖C‖ ^ 2 - 2 * ‖1 + d j‖ * ‖C‖ * ‖Δ‖ ≤
          ‖(n : ℂ) * dualSmaleQuotient n (fun k => 1 + d k) j‖ ^ 2 := by
        rw [hA_norm] at hcross
        rw [hQ_eq, hsq_exp, hA_norm, mul_pow]
        linarith only [hcross, sq_nonneg ‖Δ‖]
      have hw2_nn : 0 ≤ ‖1 + d j‖ ^ 2 := sq_nonneg _
      have hmul := mul_le_mul_of_nonneg_left
        (show ‖1 + d j‖ ^ 2 * ‖C‖ ^ 2 - 2 * ‖1 + d j‖ * ‖C‖ * ‖Δ‖ - 1 ≤
          ‖(n : ℂ) * dualSmaleQuotient n (fun k => 1 + d k) j‖ ^ 2 - 1 by linarith only [hQ_lb]) hw2_nn
      have hlhs_ring :
          ‖1 + d j‖ ^ 2 * (‖1 + d j‖ ^ 2 * ‖C‖ ^ 2 - 2 * ‖1 + d j‖ * ‖C‖ * ‖Δ‖ - 1) =
          ‖C‖ ^ 2 * ‖1 + d j‖ ^ 4 - ‖1 + d j‖ ^ 2 - 2 * ‖C‖ * ‖1 + d j‖ ^ 3 * ‖Δ‖ := by ring
      linarith only [hmul, hlhs_ring]
    have hsum_pt := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hpt j)
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_pt
    rw [hsum_w4, hsum_w2] at hsum_pt
    exact hsum_pt
  -- Bound `Q4 ≥ 4 * t * Sx - (t / (1 - t)) * ρ ^ 2 * V`:
  have hQ4_lb : 4 * t * Sx - (t / (1 - t)) * ρ ^ 2 * V ≤ Q4 := by
    have hsum4 : ∑ j : Fin m, (4 * t * (d j).re ^ 2 - (t / (1 - t)) * (‖d j‖ ^ 2) ^ 2) ≤ Q4 :=
      Finset.sum_le_sum (fun j _ => sq_two_mul_add_ge ht1 (d j).re (‖d j‖ ^ 2))
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum4
    have h4_le : ∑ j : Fin m, (‖d j‖ ^ 2) ^ 2 ≤ ρ ^ 2 * V := by
      dsimp only [V]
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro j _
      have h2 : ‖d j‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hd j) 2
      nlinarith only [h2, sq_nonneg ‖d j‖]
    have ht_div_nn : 0 ≤ t / (1 - t) := div_nonneg ht0 (by linarith only [ht1])
    have hscaled := mul_le_mul_of_nonneg_left h4_le ht_div_nn
    have hSx_eq : (∑ x : Fin m, (d x).re ^ 2) = Sx := rfl
    rw [hSx_eq] at hsum4
    linarith only [hsum4, hscaled]
  -- Bound `(‖C‖ ^ 2 - 1) * (m + 2 * V)`:
  have hm2V_lb : (m : ℝ) ≤ (m : ℝ) + 2 * V := by linarith
  have hm2V_ub : (m : ℝ) + 2 * V ≤ (m : ℝ) * (1 + 2 * ρ ^ 2) := by linarith
  have hC_term_lb :
      -((2 : ℝ) / ((m - 1 : ℕ) : ℝ)) * (1 + 2 * ρ ^ 2) * Sx +
        ((2 : ℝ) / ((m - 1 : ℕ) : ℝ)) * Sy -
        2 * αC * (1 + 2 * ρ ^ 2) * V ≤
      (‖C‖ ^ 2 - 1) * ((m : ℝ) + 2 * V) := by
    have hm2V_pos : 0 < (m : ℝ) + 2 * V := by linarith
    have h1 := mul_le_mul_of_nonneg_right hC_sq_lb (le_of_lt hm2V_pos)
    have hSx_part :
        -((2 : ℝ) / ((m - 1 : ℕ) : ℝ)) * (1 + 2 * ρ ^ 2) * Sx ≤
          -(2 * Sx / ((m : ℝ) * ((m - 1 : ℕ) : ℝ))) * ((m : ℝ) + 2 * V) := by
      have hdiv_nn : 0 ≤ 2 * Sx / ((m : ℝ) * ((m - 1 : ℕ) : ℝ)) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hm2V_ub hdiv_nn
      have heq : (2 * Sx / ((m : ℝ) * ((m - 1 : ℕ) : ℝ))) * ((m : ℝ) * (1 + 2 * ρ ^ 2)) =
          ((2 : ℝ) / ((m - 1 : ℕ) : ℝ)) * (1 + 2 * ρ ^ 2) * Sx := by
        field_simp [ne_of_gt hm_pos, ne_of_gt hm1_pos]
      linarith
    have hSy_part :
        ((2 : ℝ) / ((m - 1 : ℕ) : ℝ)) * Sy ≤
          (2 * Sy / ((m : ℝ) * ((m - 1 : ℕ) : ℝ))) * ((m : ℝ) + 2 * V) := by
      have hdiv_nn : 0 ≤ 2 * Sy / ((m : ℝ) * ((m - 1 : ℕ) : ℝ)) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hm2V_lb hdiv_nn
      have heq : (2 * Sy / ((m : ℝ) * ((m - 1 : ℕ) : ℝ))) * (m : ℝ) =
          ((2 : ℝ) / ((m - 1 : ℕ) : ℝ)) * Sy := by
        field_simp [ne_of_gt hm_pos, ne_of_gt hm1_pos]
      linarith
    have hα_part :
        -2 * αC * (1 + 2 * ρ ^ 2) * V ≤
          -(2 * αC * (V / (m : ℝ))) * ((m : ℝ) + 2 * V) := by
      have hdiv_nn : 0 ≤ 2 * αC * (V / (m : ℝ)) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hm2V_ub hdiv_nn
      have heq : (2 * αC * (V / (m : ℝ))) * ((m : ℝ) * (1 + 2 * ρ ^ 2)) =
          2 * αC * (1 + 2 * ρ ^ 2) * V := by
        field_simp [ne_of_gt hm_pos]
      linarith
    have hsplit_lhs :
        (-(2 * (Sx - Sy) / ((m : ℝ) * ((m - 1 : ℕ) : ℝ))) - 2 * αC * (V / (m : ℝ))) *
          ((m : ℝ) + 2 * V) =
        -(2 * Sx / ((m : ℝ) * ((m - 1 : ℕ) : ℝ))) * ((m : ℝ) + 2 * V) +
        (2 * Sy / ((m : ℝ) * ((m - 1 : ℕ) : ℝ))) * ((m : ℝ) + 2 * V) -
        (2 * αC * (V / (m : ℝ))) * ((m : ℝ) + 2 * V) := by ring
    linarith only [h1, hSx_part, hSy_part, hα_part, hsplit_lhs]
  -- Combine all bounds:
  have hQ4_C : c_lb * (4 * t * Sx - (t / (1 - t)) * ρ ^ 2 * V) ≤ ‖C‖ ^ 2 * Q4 := by
    calc c_lb * (4 * t * Sx - (t / (1 - t)) * ρ ^ 2 * V)
        ≤ c_lb * Q4 := mul_le_mul_of_nonneg_left hQ4_lb hc_lb_nn
      _ ≤ ‖C‖ ^ 2 * Q4 := mul_le_mul_of_nonneg_right hC_sq_clb hQ4_nn
  have hrew :
      ‖C‖ ^ 2 * ((m : ℝ) + 2 * V + Q4) - ((m : ℝ) + V) =
      V + ‖C‖ ^ 2 * Q4 + (‖C‖ ^ 2 - 1) * ((m : ℝ) + 2 * V) := by ring
  rw [hm2_eq] at hμx hμy
  have hfinal_lin :
      μ * Sx + μ * Sy ≤
      (Sx + Sy) + c_lb * (4 * t * Sx - (t / (1 - t)) * ρ ^ 2 * (Sx + Sy)) +
      (-((2 : ℝ) / ((m - 1 : ℕ) : ℝ)) * (1 + 2 * ρ ^ 2) * Sx +
        ((2 : ℝ) / ((m - 1 : ℕ) : ℝ)) * Sy -
        2 * αC * (1 + 2 * ρ ^ 2) * (Sx + Sy)) -
      2 * C_ub * (1 + ρ) ^ 3 * εD * (Sx + Sy) := by
    have hcoeff_x :
        μ * Sx ≤
        (1 + 4 * t * c_lb - ((2 : ℝ) / ((m - 1 : ℕ) : ℝ)) * (1 + 2 * ρ ^ 2) -
          c_lb * (t / (1 - t)) * ρ ^ 2 - 2 * αC * (1 + 2 * ρ ^ 2) -
          2 * C_ub * (1 + ρ) ^ 3 * εD) * Sx :=
      mul_le_mul_of_nonneg_right hμx hSx_nn
    have hcoeff_y :
        μ * Sy ≤
        (1 + (2 : ℝ) / ((m - 1 : ℕ) : ℝ) -
          c_lb * (t / (1 - t)) * ρ ^ 2 - 2 * αC * (1 + 2 * ρ ^ 2) -
          2 * C_ub * (1 + ρ) ^ 3 * εD) * Sy :=
      mul_le_mul_of_nonneg_right hμy hSy_nn
    have hrhs_eq :
        (1 + 4 * t * c_lb - ((2 : ℝ) / ((m - 1 : ℕ) : ℝ)) * (1 + 2 * ρ ^ 2) -
          c_lb * (t / (1 - t)) * ρ ^ 2 - 2 * αC * (1 + 2 * ρ ^ 2) -
          2 * C_ub * (1 + ρ) ^ 3 * εD) * Sx +
        (1 + (2 : ℝ) / ((m - 1 : ℕ) : ℝ) -
          c_lb * (t / (1 - t)) * ρ ^ 2 - 2 * αC * (1 + 2 * ρ ^ 2) -
          2 * C_ub * (1 + ρ) ^ 3 * εD) * Sy =
        (Sx + Sy) + c_lb * (4 * t * Sx - (t / (1 - t)) * ρ ^ 2 * (Sx + Sy)) +
        (-((2 : ℝ) / ((m - 1 : ℕ) : ℝ)) * (1 + 2 * ρ ^ 2) * Sx +
          ((2 : ℝ) / ((m - 1 : ℕ) : ℝ)) * Sy -
          2 * αC * (1 + 2 * ρ ^ 2) * (Sx + Sy)) -
        2 * C_ub * (1 + ρ) ^ 3 * εD * (Sx + Sy) := by ring
    linarith only [hcoeff_x, hcoeff_y, hrhs_eq]
  rw [hV_eq] at hQ4_C hC_term_lb hres_sum hrew hmain_split ⊢
  linarith only [hfinal_lin, hQ4_C, hC_term_lb, hres_sum, hrew, hmain_split]

/-! ### Part 3: Scale-Invariant Centered Ball Dichotomy Wrapper -/

/-- Mean of an `m`-tuple of complex numbers. -/
noncomputable def tupleMean (m : ℕ) (w : Fin m → ℂ) : ℂ :=
  (∑ k : Fin m, w k) / (m : ℂ)

/-- From the centered weighted-`L^2` curvature lower bound, deduce the strict Dual Smale dichotomy
    for any tuple `w : Fin (n - 1) → ℂ` with `w̄ ≠ 0` and `∀ j, ‖w j - w̄‖ ≤ ρ * ‖w̄‖`. -/
theorem centered_dichotomy_of_curvature {n : ℕ} (hn : 2 ≤ n)
    (w : Fin (n - 1) → ℂ) {ρ μ : ℝ} (hμ : 0 < μ)
    (hmean_ne : tupleMean (n - 1) w ≠ 0)
    (hball : ∀ j : Fin (n - 1), ‖w j - tupleMean (n - 1) w‖ ≤ ρ * ‖tupleMean (n - 1) w‖)
    (hcurv : ∀ d : Fin (n - 1) → ℂ, (∑ k, d k = 0) → (∀ k, ‖d k‖ ≤ ρ) →
      μ * (∑ j, ‖d j‖ ^ 2) ≤
        ∑ j, ‖1 + d j‖ ^ 2 * (‖(n : ℂ) * dualSmaleQuotient n (fun k => 1 + d k) j‖ ^ 2 - 1)) :
    (∃ j : Fin (n - 1), 1 < ‖(n : ℂ) * dualSmaleQuotient n w j‖) ∨
      (∀ j : Fin (n - 1), w j = w ⟨0, by omega⟩) := by
  let m : ℕ := n - 1
  set wbar : ℂ := tupleMean m w
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let d : Fin m → ℂ := fun k => (w k - wbar) / wbar
  have hd_sum : ∑ k : Fin m, d k = 0 := by
    dsimp only [d]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have hwbar_mul : (m : ℂ) * wbar = ∑ k : Fin m, w k := by
      dsimp only [wbar, tupleMean]; field_simp [hm_ne]
    rw [hwbar_mul, sub_self, zero_div]
  have hd_le : ∀ k : Fin m, ‖d k‖ ≤ ρ := by
    intro k
    dsimp only [d]
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hmean_ne)]
    exact hball k
  have h1d : ∀ k : Fin m, 1 + d k = wbar⁻¹ * w k := by
    intro k; dsimp only [d]; field_simp [hmean_ne]; ring
  have hQ_eq : ∀ j : Fin m,
      dualSmaleQuotient n (fun k => 1 + d k) j = dualSmaleQuotient n w j := by
    intro j
    have hfun : (fun k : Fin m => 1 + d k) = (fun k => wbar⁻¹ * w k) := funext h1d
    rw [hfun]
    exact dualSmaleQuotient_scale w j (inv_ne_zero hmean_ne)
  by_cases hconst : ∀ j : Fin m, w j = w ⟨0, by omega⟩
  · exact Or.inr hconst
  · left
    push Not at hconst
    rcases hconst with ⟨j₀, hj₀⟩
    have hd_nz : ∃ j : Fin m, d j ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 := hall ⟨0, by omega⟩
      have hj := hall j₀
      have h1 : w ⟨0, by omega⟩ = wbar := by
        dsimp only [d] at h0; exact sub_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right hmean_ne)
      have h2 : w j₀ = wbar := by
        dsimp only [d] at hj; exact sub_eq_zero.mp ((div_eq_zero_iff.mp hj).resolve_right hmean_ne)
      exact hj₀ (h2.trans h1.symm)
    rcases hd_nz with ⟨j₁, hj₁⟩
    have hV_pos : 0 < ∑ j : Fin m, ‖d j‖ ^ 2 :=
      Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨j₁, Finset.mem_univ j₁, sq_pos_of_pos (norm_pos_iff.mpr hj₁)⟩
    have hsum_pos : 0 < ∑ j : Fin m,
        ‖1 + d j‖ ^ 2 * (‖(n : ℂ) * dualSmaleQuotient n w j‖ ^ 2 - 1) := by
      have hcurv' := hcurv d hd_sum hd_le
      simp_rw [hQ_eq] at hcurv'
      exact lt_of_lt_of_le (mul_pos hμ hV_pos) hcurv'
    by_contra hall_le
    push Not at hall_le
    have hsum_le : ∑ j : Fin m,
        ‖1 + d j‖ ^ 2 * (‖(n : ℂ) * dualSmaleQuotient n w j‖ ^ 2 - 1) ≤ 0 := by
      apply Finset.sum_nonpos; intro j _
      have hle1 : ‖(n : ℂ) * dualSmaleQuotient n w j‖ ^ 2 - 1 ≤ 0 := by
        have := pow_le_pow_left₀ (norm_nonneg _) (hall_le j) 2
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hle1
    linarith

/-! ### Part 4: Universal All-`n` (`n ≥ 5`) Theorem at Uniform Radius `ρ = 1 / 4` -/

/-- **UNIVERSAL ALL-DEGREE (`n ≥ 5`) EXPLICIT LOCAL BALL THEOREM (`ρ = 1 / 4`)**:
    For EVERY degree `n ≥ 5` and EVERY `w : Fin (n - 1) → ℂ` with mean `w̄ ≠ 0` and
    `∀ j, ‖w j - w̄‖ ≤ (1 / 4) * ‖w̄‖`, either there exists `j` with
    `1 < ‖(n : ℂ) * dualSmaleQuotient n w j‖` or all `w j` coincide! -/
theorem all_n_centered_local_ball {n : ℕ} (hn : 5 ≤ n) (w : Fin (n - 1) → ℂ)
    (hmean_ne : tupleMean (n - 1) w ≠ 0)
    (hball : ∀ j : Fin (n - 1), ‖w j - tupleMean (n - 1) w‖ ≤ (1 / 4 : ℝ) * ‖tupleMean (n - 1) w‖) :
    (∃ j : Fin (n - 1), 1 < ‖(n : ℂ) * dualSmaleQuotient n w j‖) ∨
      (∀ j : Fin (n - 1), w j = w ⟨0, by omega⟩) := by
  refine centered_dichotomy_of_curvature (by omega) w (μ := (1 / 30 : ℝ)) (by norm_num) hmean_ne hball ?_
  intro d hsum hd
  let m : ℕ := n - 1
  have hm4 : 4 ≤ m := by omega
  have hm_real : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
  have hm1_real : (3 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ n - 2 by omega)
  have hm2_real : (2 : ℝ) ≤ ((n - 3 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n - 3 by omega)
  have h1_div_m1 : (1 : ℝ) / ((n - 2 : ℕ) : ℝ) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h2_div_m1 : (2 : ℝ) / ((n - 2 : ℕ) : ℝ) ≤ 2 / 3 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  refine master_weighted_L2_centered_lower_bound hn d hsum
    (ρ := 1 / 4) (B0 := 20 / 9) (t := 1 / 5) (αC := 1 / 6)
    (εD := (5 / 9 : ℝ) ^ 5 / (4 * (11 / 36 : ℝ) ^ 2)) (μ := 1 / 30)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hd ?_ ?_ ?_ ?_ ?_ ?_
  · -- `αC` bound for all `n ≥ 5`:
    have hprod : (6 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ) := by nlinarith
    have hdiv : (2 : ℝ) / (((n - 2 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ)) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith [show (1 / 4 : ℝ) ^ 2 / (1 - 1 / 4) = 1 / 12 by norm_num]
  · -- Uniform quadratic dominance `f_m(s) ≤ f_4(s) ≤ ((1 - s) + (20/9) * s)^2` on `[0, 1]`:
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    have hs1 : s ≤ 1 := hs.2
    have hnm_eq : ((n - 1 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ) = 1 + 1 / ((n - 2 : ℕ) : ℝ) := by
      have h1 : ((n - 1 : ℕ) : ℝ) = ((n - 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show n - 1 = (n - 2) + 1 by omega)
      rw [h1]; field_simp [show ((n - 2 : ℕ) : ℝ) ≠ 0 by linarith]
    rw [hnm_eq]
    have hpos_coeff : 0 ≤ (1 + s * ((1 / 4 : ℝ) / (1 - 1 / 4))) ^ 2 +
        s ^ 2 / (1 - (1 / 4 : ℝ)) ^ 2 - (1 - s) ^ 2 := by
      have heq : (1 + s * ((1 / 4 : ℝ) / (1 - 1 / 4))) ^ 2 +
          s ^ 2 / (1 - (1 / 4 : ℝ)) ^ 2 - (1 - s) ^ 2 =
          (8 / 3 : ℝ) * s + (8 / 9 : ℝ) * s ^ 2 := by ring
      rw [heq]; nlinarith
    have hstep1 :
        (1 + 1 / ((n - 2 : ℕ) : ℝ)) * (1 + s * ((1 / 4 : ℝ) / (1 - 1 / 4))) ^ 2 +
          (1 + 1 / ((n - 2 : ℕ) : ℝ)) * s ^ 2 / (1 - (1 / 4 : ℝ)) ^ 2 -
          1 / ((n - 2 : ℕ) : ℝ) * (1 - s) ^ 2 ≤
        (1 + 1 / 3) * (1 + s * ((1 / 4 : ℝ) / (1 - 1 / 4))) ^ 2 +
          (1 + 1 / 3) * s ^ 2 / (1 - (1 / 4 : ℝ)) ^ 2 -
          (1 / 3 : ℝ) * (1 - s) ^ 2 := by
      have hdiff :
          ((1 + 1 / 3) * (1 + s * ((1 / 4 : ℝ) / (1 - 1 / 4))) ^ 2 +
            (1 + 1 / 3) * s ^ 2 / (1 - (1 / 4 : ℝ)) ^ 2 - (1 / 3 : ℝ) * (1 - s) ^ 2) -
          ((1 + 1 / ((n - 2 : ℕ) : ℝ)) * (1 + s * ((1 / 4 : ℝ) / (1 - 1 / 4))) ^ 2 +
            (1 + 1 / ((n - 2 : ℕ) : ℝ)) * s ^ 2 / (1 - (1 / 4 : ℝ)) ^ 2 -
            1 / ((n - 2 : ℕ) : ℝ) * (1 - s) ^ 2) =
          (1 / 3 - 1 / ((n - 2 : ℕ) : ℝ)) *
            ((1 + s * ((1 / 4 : ℝ) / (1 - 1 / 4))) ^ 2 + s ^ 2 / (1 - (1 / 4 : ℝ)) ^ 2 - (1 - s) ^ 2) := by
        ring
      have hmul_nn := mul_nonneg (by linarith : 0 ≤ 1 / 3 - 1 / ((n - 2 : ℕ) : ℝ)) hpos_coeff
      linarith
    have hstep2 :
        (1 + 1 / 3 : ℝ) * (1 + s * ((1 / 4 : ℝ) / (1 - 1 / 4))) ^ 2 +
          (1 + 1 / 3 : ℝ) * s ^ 2 / (1 - (1 / 4 : ℝ)) ^ 2 - (1 / 3 : ℝ) * (1 - s) ^ 2 ≤
        ((1 - s) + s * (20 / 9 : ℝ)) ^ 2 := by
      have hdiff :
          ((1 - s) + s * (20 / 9 : ℝ)) ^ 2 -
          ((1 + 1 / 3 : ℝ) * (1 + s * ((1 / 4 : ℝ) / (1 - 1 / 4))) ^ 2 +
            (1 + 1 / 3 : ℝ) * s ^ 2 / (1 - (1 / 4 : ℝ)) ^ 2 - (1 / 3 : ℝ) * (1 - s) ^ 2) =
          s * ((8 / 9 : ℝ) - (56 / 81 : ℝ) * s) := by ring
      nlinarith
    linarith
  · -- Uniform `εD` bound: `(B^n - A^n - n*(B-A)*A^(n-1)) / (m*(B-A)^2) ≤ (5/9)^5 / (4*(11/36)^2)`:
    have hB : (1 / 4 : ℝ) * (20 / 9) = 5 / 9 := by norm_num
    have hBA : (1 / 4 : ℝ) * (20 / 9) - 1 / 4 = 11 / 36 := by norm_num
    rw [hB, show (5 / 9 : ℝ) - 1 / 4 = 11 / 36 by norm_num]
    have hsub_nn : 0 ≤ (1 / 4 : ℝ) ^ n + (n : ℝ) * (11 / 36 : ℝ) * (1 / 4 : ℝ) ^ (n - 1) := by positivity
    have hpow_le : (5 / 9 : ℝ) ^ n ≤ (5 / 9 : ℝ) ^ 5 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    have hden_ge : 4 * (11 / 36 : ℝ) ^ 2 ≤ ((n - 1 : ℕ) : ℝ) * (11 / 36 : ℝ) ^ 2 := by
      nlinarith
    have hden1_pos : 0 < ((n - 1 : ℕ) : ℝ) * (11 / 36 : ℝ) ^ 2 := by nlinarith
    have hden2_pos : 0 < 4 * (11 / 36 : ℝ) ^ 2 := by norm_num
    calc ((5 / 9 : ℝ) ^ n - (1 / 4 : ℝ) ^ n - (n : ℝ) * (11 / 36 : ℝ) * (1 / 4 : ℝ) ^ (n - 1)) /
            (((n - 1 : ℕ) : ℝ) * (11 / 36 : ℝ) ^ 2)
        ≤ (5 / 9 : ℝ) ^ n / (((n - 1 : ℕ) : ℝ) * (11 / 36 : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt hden1_pos)
      _ ≤ (5 / 9 : ℝ) ^ 5 / (((n - 1 : ℕ) : ℝ) * (11 / 36 : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right hpow_le (le_of_lt hden1_pos)
      _ ≤ (5 / 9 : ℝ) ^ 5 / (4 * (11 / 36 : ℝ) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) hden2_pos hden_ge
  · -- `c_lb ≥ 0`:
    nlinarith
  · -- `hμx` (`μ = 1 / 30` uniformly for all `n ≥ 5`):
    have hclb_ge : (15 / 16 : ℝ) ≤ 1 - ((2 : ℝ) / ((n - 2 : ℕ) : ℝ) + 2 * (1 / 6)) * (1 / 4) ^ 2 := by
      nlinarith
    have hclb_le : 1 - ((2 : ℝ) / ((n - 2 : ℕ) : ℝ) + 2 * (1 / 6)) * (1 / 4) ^ 2 ≤ 1 := by
      have : 0 ≤ ((2 : ℝ) / ((n - 2 : ℕ) : ℝ) + 2 * (1 / 6)) * (1 / 4) ^ 2 := by positivity
      linarith
    have hCub_le : 1 + ((1 : ℝ) / ((n - 2 : ℕ) : ℝ) + 1 / 6) * (1 / 4) ^ 2 ≤ 33 / 32 := by
      nlinarith
    have hε_val : (5 / 9 : ℝ) ^ 5 / (4 * (11 / 36 : ℝ) ^ 2) ≤ 142 / 1000 := by norm_num
    nlinarith
  · -- `hμy` (`μ = 1 / 30` uniformly for all `n ≥ 5`):
    have hclb_le : 1 - ((2 : ℝ) / ((n - 2 : ℕ) : ℝ) + 2 * (1 / 6)) * (1 / 4) ^ 2 ≤ 1 := by
      have : 0 ≤ ((2 : ℝ) / ((n - 2 : ℕ) : ℝ) + 2 * (1 / 6)) * (1 / 4) ^ 2 := by positivity
      linarith
    have hCub_le : 1 + ((1 : ℝ) / ((n - 2 : ℕ) : ℝ) + 1 / 6) * (1 / 4) ^ 2 ≤ 33 / 32 := by
      nlinarith
    have hε_val : (5 / 9 : ℝ) ^ 5 / (4 * (11 / 36 : ℝ) ^ 2) ≤ 142 / 1000 := by norm_num
    have h2m_nn : (0 : ℝ) ≤ (2 : ℝ) / ((n - 2 : ℕ) : ℝ) := by positivity
    nlinarith

/-! ### Part 5: Sharp Degree-11 Zero-Box Stage-0 Local Ball Theorems -/

/-- **SHARP DEGREE-11 CENTERED LOCAL BALL THEOREM (`ρ = 9 / 25 = 0.36`, ZERO BOXES)**:
    For EVERY `w : Fin 10 → ℂ` with mean `w̄ ≠ 0` and `∀ j, ‖w j - w̄‖ ≤ (9 / 25) * ‖w̄‖`,
    either there exists `j : Fin 10` with `1 < ‖(11 : ℂ) * dualSmaleQuotient 11 w j‖`
    or all `w j` coincide! -/
theorem degree11_centered_local_ball (w : Fin 10 → ℂ)
    (hmean_ne : tupleMean 10 w ≠ 0)
    (hball : ∀ j : Fin 10, ‖w j - tupleMean 10 w‖ ≤ (9 / 25 : ℝ) * ‖tupleMean 10 w‖) :
    (∃ j : Fin 10, 1 < ‖(11 : ℂ) * dualSmaleQuotient 11 w j‖) ∨
      (∀ j : Fin 10, w j = w 0) := by
  refine centered_dichotomy_of_curvature (n := 11) (by omega) w (μ := (3 / 10 : ℝ))
    (by norm_num) hmean_ne hball ?_
  intro d hsum hd
  refine master_weighted_L2_centered_lower_bound (n := 11) (by omega) d hsum
    (ρ := 9 / 25) (B0 := 75 / 32) (t := 1 / 5) (αC := 17 / 80)
    (εD := 66 / 1000) (μ := 3 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hd ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · -- Quadratic dominance on `[0, 1]` for `n = 11, ρ = 9/25, B0 = (3/2)/(16/25) = 75/32`:
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    have hs1 : s ≤ 1 := hs.2
    have hdiff :
        ((1 - s) + s * (75 / 32 : ℝ)) ^ 2 -
        (((11 - 1 : ℕ) : ℝ) / ((11 - 2 : ℕ) : ℝ) * (1 + s * ((9 / 25 : ℝ) / (1 - 9 / 25))) ^ 2 +
          ((11 - 1 : ℕ) : ℝ) / ((11 - 2 : ℕ) : ℝ) * s ^ 2 / (1 - (9 / 25 : ℝ)) ^ 2 -
          (1 : ℝ) / ((11 - 2 : ℕ) : ℝ) * (1 - s) ^ 2) =
        s * ((175 / 144 : ℝ) - (1175 / 1024 : ℝ) * s) := by norm_num; ring
    nlinarith only [hdiff, hs0, hs1]
  · norm_num
  · norm_num
  · norm_num
  · norm_num

/-- **DEGREE-11 STAGE-0 UNIT-DISK LOCAL BALL THEOREM (`δ = 1 / 5 = 0.20`, ZERO BOXES, ALL 10 VARS!)**:
    For EVERY `w : Fin 10 → ℂ` with `w 0 = 1`, `∀ j, ‖w j‖ ≤ 1`, and `∀ j, ‖w j - 1‖ ≤ 1 / 5`,
    either there exists `j : Fin 10` with `1 < ‖(11 : ℂ) * dualSmaleQuotient 11 w j‖`
    or `∀ j : Fin 10, w j = 1`! -/
theorem degree11_stage0_unit_disk_ball (w : Fin 10 → ℂ)
    (hw0 : w 0 = 1) (hdisk : ∀ j : Fin 10, ‖w j‖ ≤ 1)
    (hball : ∀ j : Fin 10, ‖w j - 1‖ ≤ (1 / 5 : ℝ)) :
    (∃ j : Fin 10, 1 < ‖(11 : ℂ) * dualSmaleQuotient 11 w j‖) ∨
      (∀ j : Fin 10, w j = 1) := by
  set z : Fin 10 → ℂ := fun k => 1 - w k
  have hz0 : z 0 = 0 := by dsimp only [z]; rw [hw0, sub_self]
  have hz_norm : ∀ k : Fin 10, ‖z k‖ ≤ 1 / 5 := by
    intro k
    have : z k = -(w k - 1) := by dsimp only [z]; ring
    rw [this, norm_neg]; exact hball k
  have hz_re_nn : ∀ k : Fin 10, 0 ≤ (z k).re := by
    intro k
    have hns : Complex.normSq (w k) ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [hdisk k, norm_nonneg (w k)]
    have hw_eq : w k = 1 - z k := by dsimp only [z]; ring
    rw [hw_eq, Complex.normSq_apply] at hns
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, zero_sub] at hns
    nlinarith [sq_nonneg (z k).re, sq_nonneg (z k).im]
  have hz_sq : ∀ k : Fin 10, (z k).re ^ 2 + (z k).im ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by
    intro k
    have h := pow_le_pow_left₀ (norm_nonneg (z k)) (hz_norm k) 2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
    nlinarith
  set zbar : ℂ := tupleMean 10 z
  have hwbar_eq : tupleMean 10 w = 1 - zbar := by
    dsimp only [tupleMean, zbar, z]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
    ring
  have hzbar_norm : ‖zbar‖ ≤ 9 / 50 := by
    dsimp only [zbar, tupleMean]
    rw [norm_div, Complex.norm_natCast]
    norm_num
    have hsum_erase : ∑ k : Fin 10, z k = ∑ k ∈ (Finset.univ : Finset (Fin 10)).erase 0, z k := by
      rw [← Finset.add_sum_erase Finset.univ z (Finset.mem_univ 0), hz0, zero_add]
    rw [hsum_erase]
    have hle : ‖∑ k ∈ (Finset.univ : Finset (Fin 10)).erase 0, z k‖ ≤ 9 * (1 / 5 : ℝ) := by
      calc ‖∑ k ∈ (Finset.univ : Finset (Fin 10)).erase 0, z k‖
          ≤ ∑ k ∈ (Finset.univ : Finset (Fin 10)).erase 0, ‖z k‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ (Finset.univ : Finset (Fin 10)).erase 0, (1 / 5 : ℝ) :=
            Finset.sum_le_sum (fun k _ => hz_norm k)
        _ = 9 * (1 / 5 : ℝ) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0),
                Finset.card_univ, Fintype.card_fin]; norm_num
    linarith
  have hwbar_lb : (41 / 50 : ℝ) ≤ ‖tupleMean 10 w‖ := by
    rw [hwbar_eq]
    have h1 := norm_sub_norm_le (1 : ℂ) zbar
    rw [norm_one] at h1
    linarith
  have hmean_ne : tupleMean 10 w ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hwbar_lb; linarith
  have hcentered : ∀ j : Fin 10, ‖w j - tupleMean 10 w‖ ≤ (9 / 25 : ℝ) * ‖tupleMean 10 w‖ := by
    intro j
    have hdiff_eq : w j - tupleMean 10 w = zbar - z j := by
      rw [hwbar_eq]; dsimp only [z]; ring
    rw [hdiff_eq]
    by_cases hj0 : j = 0
    · subst hj0
      rw [hz0, sub_zero]
      linarith
    · -- Average of the remaining 8 entries `k ∈ (univ.erase 0).erase j`:
      set S : Finset (Fin 10) := ((Finset.univ : Finset (Fin 10)).erase 0).erase j
      have hj_mem : j ∈ (Finset.univ : Finset (Fin 10)).erase 0 :=
        Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩
      have hS_card : S.card = 8 := by
        dsimp only [S]
        rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ 0),
            Finset.card_univ, Fintype.card_fin]
      set zavg : ℂ := (∑ k ∈ S, z k) / 8
      have hsum_all : ∑ k : Fin 10, z k = z j + 8 * zavg := by
        rw [← Finset.add_sum_erase Finset.univ z (Finset.mem_univ 0), hz0, zero_add]
        rw [← Finset.add_sum_erase ((Finset.univ : Finset (Fin 10)).erase 0) z hj_mem]
        dsimp only [S, zavg]; ring
      have hzavg_re_nn : 0 ≤ zavg.re := by
        dsimp only [zavg]
        have h8 : (8 : ℂ) = ((8 : ℝ) : ℂ) := by norm_num
        rw [h8, Complex.div_ofReal_re, Complex.re_sum]
        exact div_nonneg (Finset.sum_nonneg (fun k _ => hz_re_nn k)) (by norm_num)
      have hzavg_norm : ‖zavg‖ ≤ 1 / 5 := by
        dsimp only [zavg]
        rw [norm_div, Complex.norm_ofNat]
        have hle : ‖∑ k ∈ S, z k‖ ≤ 8 * (1 / 5 : ℝ) := by
          calc ‖∑ k ∈ S, z k‖ ≤ ∑ k ∈ S, ‖z k‖ := norm_sum_le _ _
            _ ≤ ∑ _k ∈ S, (1 / 5 : ℝ) := Finset.sum_le_sum (fun k _ => hz_norm k)
            _ = 8 * (1 / 5 : ℝ) := by rw [Finset.sum_const, hS_card]; norm_num
        linarith
      have hzavg_sq : zavg.re ^ 2 + zavg.im ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by
        have h := pow_le_pow_left₀ (norm_nonneg zavg) hzavg_norm 2
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
        nlinarith
      -- Check `100 * ‖zbar - z j‖ ^ 2 ≤ 100 * (9 / 25) ^ 2 * ‖1 - zbar‖ ^ 2` by 1-line quadratic SOS!
      set x : ℝ := (z j).re
      set y : ℝ := (z j).im
      set a : ℝ := zavg.re
      set b : ℝ := zavg.im
      have h10_lhs : 100 * ‖zbar - z j‖ ^ 2 = (9 * x - 8 * a) ^ 2 + (9 * y - 8 * b) ^ 2 := by
        have h10 : (10 : ℂ) * (zbar - z j) = -(9 * z j - 8 * zavg) := by
          dsimp only [zbar, tupleMean]; rw [hsum_all]; ring
        have hnorm : ‖(10 : ℂ) * (zbar - z j)‖ ^ 2 = 100 * ‖zbar - z j‖ ^ 2 := by
          rw [norm_mul, Complex.norm_ofNat]; ring
        rw [← hnorm, h10, norm_neg, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, add_zero]
        dsimp only [x, y, a, b]; ring
      have h10_rhs : 100 * ‖tupleMean 10 w‖ ^ 2 = (10 - x - 8 * a) ^ 2 + (y + 8 * b) ^ 2 := by
        have h10 : (10 : ℂ) * tupleMean 10 w = 10 - z j - 8 * zavg := by
          rw [hwbar_eq]; dsimp only [zbar, tupleMean]; rw [hsum_all]; ring
        have hnorm : ‖(10 : ℂ) * tupleMean 10 w‖ ^ 2 = 100 * ‖tupleMean 10 w‖ ^ 2 := by
          rw [norm_mul, Complex.norm_ofNat]; ring
        rw [← hnorm, h10, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, add_zero]
        dsimp only [x, y, a, b]; ring
      have hx_nn : 0 ≤ x := hz_re_nn j
      have hsq_xy : x ^ 2 + y ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := hz_sq j
      have hsq_ab : a ^ 2 + b ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := hzavg_sq
      have h100_le : 100 * ‖zbar - z j‖ ^ 2 ≤ (9 / 25 : ℝ) ^ 2 * (100 * ‖tupleMean 10 w‖ ^ 2) := by
        rw [h10_lhs, h10_rhs]
        have hyb : (9 * y - 8 * b) ^ 2 ≤ 153 * y ^ 2 + 136 * b ^ 2 := by
          nlinarith only [sq_nonneg (y + b)]
        have hxa : (9 * x - 8 * a) ^ 2 ≤ 81 * x ^ 2 + 64 * a ^ 2 := by
          nlinarith only [mul_nonneg hx_nn hzavg_re_nn]
        have hcs : (x + 8 * a) ^ 2 ≤ 65 * (x ^ 2 + a ^ 2) := by
          nlinarith only [sq_nonneg (8 * x - a)]
        set u : ℝ := x + 8 * a
        have hu_eq : 10 - x - 8 * a = 10 - u := by dsimp only [u]; ring
        rw [hu_eq]
        have hquad_u :
            289 * (1 / 5 : ℝ) ^ 2 - (72 / 65 : ℝ) * u ^ 2 ≤ (9 / 25 : ℝ) ^ 2 * (10 - u) ^ 2 := by
          have hid :
              (9 / 25 : ℝ) ^ 2 * (10 - u) ^ 2 - (289 * (1 / 5 : ℝ) ^ 2 - (72 / 65 : ℝ) * u ^ 2) =
              (10053 / 8125 : ℝ) * (u - 1170 / 1117) ^ 2 + 1187 / 27925 := by ring
          nlinarith only [hid, sq_nonneg (u - 1170 / 1117)]
        have hlhs_ub : (9 * x - 8 * a) ^ 2 + (9 * y - 8 * b) ^ 2 ≤
            289 * (1 / 5 : ℝ) ^ 2 - 72 * (x ^ 2 + a ^ 2) := by
          linarith only [hyb, hxa, hsq_xy, hsq_ab]
        have hcs_scaled : (72 / 65 : ℝ) * u ^ 2 ≤ 72 * (x ^ 2 + a ^ 2) := by
          dsimp only [u]; linarith only [hcs]
        linarith only [hlhs_ub, hcs_scaled, hquad_u, sq_nonneg (y + 8 * b)]
      nlinarith only [h100_le, norm_nonneg (zbar - z j), norm_nonneg (tupleMean 10 w)]
  rcases degree11_centered_local_ball w hmean_ne hcentered with hstrict | hconst
  · exact Or.inl hstrict
  · right; intro j; rw [hconst j, hw0]

/-- **DEGREE-11 UNRESTRICTED DISK LOCAL BALL THEOREM (`δ = 1 / 6`, ZERO BOXES, NO `‖w j‖ ≤ 1`)**:
    For EVERY `w : Fin 10 → ℂ` with `∀ j, ‖w j - 1‖ ≤ 1 / 6`, either there exists `j` with
    `1 < ‖(11 : ℂ) * dualSmaleQuotient 11 w j‖` or all `w j` coincide! -/
theorem degree11_unrestricted_disk_ball (w : Fin 10 → ℂ)
    (hball : ∀ j : Fin 10, ‖w j - 1‖ ≤ (1 / 6 : ℝ)) :
    (∃ j : Fin 10, 1 < ‖(11 : ℂ) * dualSmaleQuotient 11 w j‖) ∨
      (∀ j : Fin 10, w j = w 0) := by
  set z : Fin 10 → ℂ := fun k => w k - 1
  have hz_le : ∀ k : Fin 10, ‖z k‖ ≤ 1 / 6 := hball
  set zbar : ℂ := tupleMean 10 z
  have hwbar_eq : tupleMean 10 w = 1 + zbar := by
    dsimp only [tupleMean, zbar, z]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
    ring
  have hzbar_le : ‖zbar‖ ≤ 1 / 6 := by
    dsimp only [zbar, tupleMean]
    rw [norm_div, Complex.norm_natCast]
    norm_num
    have hle : ‖∑ k : Fin 10, z k‖ ≤ 10 * (1 / 6 : ℝ) := by
      calc ‖∑ k : Fin 10, z k‖ ≤ ∑ k : Fin 10, ‖z k‖ := norm_sum_le _ _
        _ ≤ ∑ _k : Fin 10, (1 / 6 : ℝ) := Finset.sum_le_sum (fun k _ => hz_le k)
        _ = 10 * (1 / 6 : ℝ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num
    linarith
  have hwbar_lb : (5 / 6 : ℝ) ≤ ‖tupleMean 10 w‖ := by
    rw [hwbar_eq]
    have h1 := norm_sub_norm_le (1 : ℂ) (-zbar)
    rw [sub_neg_eq_add, norm_one, norm_neg] at h1
    linarith
  have hmean_ne : tupleMean 10 w ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hwbar_lb; linarith
  have hcentered : ∀ j : Fin 10, ‖w j - tupleMean 10 w‖ ≤ (9 / 25 : ℝ) * ‖tupleMean 10 w‖ := by
    intro j
    have hdiff_eq : w j - tupleMean 10 w = (9 / 10 : ℂ) * z j - (∑ k ∈ Finset.univ.erase j, z k) / 10 := by
      rw [hwbar_eq]; dsimp only [zbar, tupleMean, z]
      rw [← Finset.add_sum_erase Finset.univ (fun k => w k - 1) (Finset.mem_univ j)]
      ring
    have hdiff_le : ‖w j - tupleMean 10 w‖ ≤ 3 / 10 := by
      rw [hdiff_eq]
      have h1 : ‖(9 / 10 : ℂ) * z j‖ ≤ (9 / 10 : ℝ) * (1 / 6) := by
        rw [norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_ofNat]
        nlinarith [hz_le j]
      have h2 : ‖(∑ k ∈ Finset.univ.erase j, z k) / 10‖ ≤ (9 / 10 : ℝ) * (1 / 6) := by
        rw [norm_div, Complex.norm_ofNat]
        have hs : ‖∑ k ∈ Finset.univ.erase j, z k‖ ≤ 9 * (1 / 6 : ℝ) := by
          calc ‖∑ k ∈ Finset.univ.erase j, z k‖
              ≤ ∑ k ∈ Finset.univ.erase j, ‖z k‖ := norm_sum_le _ _
            _ ≤ ∑ _k ∈ Finset.univ.erase j, (1 / 6 : ℝ) := Finset.sum_le_sum (fun k _ => hz_le k)
            _ = 9 * (1 / 6 : ℝ) := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
                    Finset.card_univ, Fintype.card_fin]; norm_num
        linarith
      calc ‖(9 / 10 : ℂ) * z j - (∑ k ∈ Finset.univ.erase j, z k) / 10‖
          ≤ ‖(9 / 10 : ℂ) * z j‖ + ‖(∑ k ∈ Finset.univ.erase j, z k) / 10‖ := norm_sub_le _ _
        _ ≤ 3 / 10 := by linarith
    linarith
  exact degree11_centered_local_ball w hmean_ne hcentered

/-! ### Part 6: Literal `Polynomial ℂ` Bridges -/

/-- Helper: lift a strict `dualSmaleQuotient` dichotomy on `w` directly to a literal polynomial `P : ℂ[X]`. -/
private theorem poly_strict_dichotomy_of_w {n : ℕ} (hn : 2 ≤ n) (P : ℂ[X])
    (w : Fin (n - 1) → ℂ) (hw : ∀ j, w j ≠ 0)
    (hP : P = polyFromInvCrits n w)
    (hdich : (∃ j : Fin (n - 1), 1 < ‖(n : ℂ) * dualSmaleQuotient n w j‖) ∨
      (∀ j : Fin (n - 1), w j = w ⟨0, by omega⟩)) :
    (∃ ζ : ℂ, (derivative P).eval ζ = 0 ∧ (1 : ℝ) / (n : ℝ) < ‖P.eval ζ / ζ‖) ∨
      (∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, P.eval z = (1 - (1 - c * z) ^ n) / ((n : ℂ) * c)) := by
  rcases hdich with ⟨j, hj⟩ | hconst
  · left
    refine ⟨(w j)⁻¹, ?_, ?_⟩
    · rw [hP]; exact is_critical_point_inv (by omega) w j (hw j)
    · rw [hP, eval_div_eq_dualSmaleQuotient w j (hw j)]
      rw [norm_mul, Complex.norm_natCast] at hj
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      rw [div_lt_iff₀ hn_pos]; linarith
  · right
    set c : ℂ := w ⟨0, by omega⟩
    refine ⟨c, hw ⟨0, by omega⟩, fun z => ?_⟩
    have hw_eq : w = fun _ => c := funext hconst
    rw [hP, hw_eq]
    exact polyFromInvCrits_const_eval (by omega) c (hw ⟨0, by omega⟩) z

/-- **LITERAL `Polynomial ℂ` DEGREE-11 STAGE-0 CENTERED LOCAL BALL THEOREM (`ρ = 9 / 25 = 0.36`)**:
    For every normalized degree-11 polynomial `P : ℂ[X]` (`P.natDegree = 11`, `P(0) = 0`, `P'(0) = 1`)
    whose inverse critical points `w_j = ζ_j⁻¹` lie within relative radius `9 / 25` of their mean `w̄ ≠ 0`,
    there exists a critical point `ζ` with `1 / 11 < ‖P(ζ) / ζ‖`, unless `P` is the unique extremal
    `P(z) = (1 - (1 - c*z)^11) / (11*c)`. -/
theorem degree11_stage0_centered_polynomial (P : ℂ[X])
    (hdeg : P.natDegree = 11) (hP0 : P.eval 0 = 0) (hP'0 : (derivative P).eval 0 = 1)
    (hcrit : ∀ w : Fin 10 → ℂ, (∀ j, w j ≠ 0) → P = polyFromInvCrits 11 w →
      tupleMean 10 w ≠ 0 ∧ ∀ j : Fin 10, ‖w j - tupleMean 10 w‖ ≤ (9 / 25 : ℝ) * ‖tupleMean 10 w‖) :
    (∃ ζ : ℂ, (derivative P).eval ζ = 0 ∧ (1 : ℝ) / 11 < ‖P.eval ζ / ζ‖) ∨
      (∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, P.eval z = (1 - (1 - c * z) ^ 11) / (11 * c)) := by
  rcases exists_invCrits_representation (n := 11) (by omega) P hdeg hP0 hP'0 with ⟨w, hw, hP, _⟩
  rcases hcrit w hw hP with ⟨hmean_ne, hball⟩
  have hdich := degree11_centered_local_ball w hmean_ne hball
  simpa using poly_strict_dichotomy_of_w (n := 11) (by omega) P w hw hP hdich

/-- **LITERAL `Polynomial ℂ` ALL-DEGREE (`n ≥ 5`) STAGE-0 CENTERED LOCAL BALL THEOREM (`ρ = 1 / 4`)**:
    For EVERY degree `n ≥ 5` and every normalized polynomial `P : ℂ[X]` (`P.natDegree = n`, `P(0) = 0`,
    `P'(0) = 1`) whose inverse critical points lie within relative radius `1 / 4` of their mean `w̄ ≠ 0`,
    there exists a critical point `ζ` with `1 / n < ‖P(ζ) / ζ‖`, unless `P` is the unique extremal. -/
theorem all_n_stage0_centered_polynomial {n : ℕ} (hn : 5 ≤ n) (P : ℂ[X])
    (hdeg : P.natDegree = n) (hP0 : P.eval 0 = 0) (hP'0 : (derivative P).eval 0 = 1)
    (hcrit : ∀ w : Fin (n - 1) → ℂ, (∀ j, w j ≠ 0) → P = polyFromInvCrits n w →
      tupleMean (n - 1) w ≠ 0 ∧
      ∀ j : Fin (n - 1), ‖w j - tupleMean (n - 1) w‖ ≤ (1 / 4 : ℝ) * ‖tupleMean (n - 1) w‖) :
    (∃ ζ : ℂ, (derivative P).eval ζ = 0 ∧ (1 : ℝ) / (n : ℝ) < ‖P.eval ζ / ζ‖) ∨
      (∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, P.eval z = (1 - (1 - c * z) ^ n) / ((n : ℂ) * c)) := by
  rcases exists_invCrits_representation (by omega) P hdeg hP0 hP'0 with ⟨w, hw, hP, _⟩
  rcases hcrit w hw hP with ⟨hmean_ne, hball⟩
  exact poly_strict_dichotomy_of_w (by omega) P w hw hP (all_n_centered_local_ball hn w hmean_ne hball)

/-- **INTRINSIC `Polynomial ℂ` DEGREE-11 STAGE-0 UNIT-DISK THEOREM (`δ = 1 / 5 = 0.20`, ZERO BOXES)**:
    For every normalized degree-11 polynomial `P : ℂ[X]` (`P.natDegree = 11`, `P(0) = 0`, `P'(0) = 1`)
    with `1` as a critical point (`P'(1) = 0`) and every critical point `ζ` satisfying `‖ζ⁻¹‖ ≤ 1`
    and `‖ζ⁻¹ - 1‖ ≤ 1 / 5`, either there exists a critical point `ζ` with `1 / 11 < ‖P(ζ) / ζ‖`,
    or `P(z) = (1 - (1 - z)^11) / 11`. -/
theorem degree11_stage0_unit_disk_polynomial (P : ℂ[X])
    (hdeg : P.natDegree = 11) (hP0 : P.eval 0 = 0) (hP'0 : (derivative P).eval 0 = 1)
    (hcrit1 : (derivative P).eval 1 = 0)
    (hcrit : ∀ ζ : ℂ, (derivative P).eval ζ = 0 → ‖ζ⁻¹‖ ≤ 1 ∧ ‖ζ⁻¹ - 1‖ ≤ (1 / 5 : ℝ)) :
    (∃ ζ : ℂ, (derivative P).eval ζ = 0 ∧ (1 : ℝ) / 11 < ‖P.eval ζ / ζ‖) ∨
      (∀ z : ℂ, P.eval z = (1 - (1 - z) ^ 11) / 11) := by
  rcases exists_invCrits_representation (n := 11) (by omega) P hdeg hP0 hP'0 with ⟨w, hw, hP, hroots⟩
  have hQne : derivative P ≠ 0 := by
    intro h0; rw [h0, Polynomial.eval_zero] at hP'0; exact zero_ne_one hP'0
  have h1mem : (1 : ℂ) ∈ (derivative P).roots := (Polynomial.mem_roots hQne).mpr hcrit1
  rw [hroots, Multiset.mem_coe, List.mem_ofFn] at h1mem
  rcases h1mem with ⟨j₀, hj₀⟩
  have hwj₀ : w j₀ = 1 := by
    have := congrArg Inv.inv hj₀
    simpa using this
  have hw_crit : ∀ j : Fin 10, ‖w j‖ ≤ 1 ∧ ‖w j - 1‖ ≤ (1 / 5 : ℝ) := by
    intro j
    have hroot : (derivative P).eval (w j)⁻¹ = 0 := by
      rw [hP]; exact is_critical_point_inv (by omega) w j (hw j)
    simpa using hcrit (w j)⁻¹ hroot
  set σ : Equiv.Perm (Fin 10) := Equiv.swap 0 j₀
  set w' : Fin 10 → ℂ := fun k => w (σ k)
  have hw'0 : w' 0 = 1 := by dsimp only [w', σ]; simp [hwj₀]
  have hdich' := degree11_stage0_unit_disk_ball w' hw'0
    (fun j => (hw_crit (σ j)).1) (fun j => (hw_crit (σ j)).2)
  rcases hdich' with ⟨j, hj⟩ | hconst'
  · left
    have hQeq : dualSmaleQuotient 11 w' j = dualSmaleQuotient 11 w (σ j) :=
      dualSmaleQuotient_comp_equiv w σ j
    rw [hQeq] at hj
    refine ⟨(w (σ j))⁻¹, ?_, ?_⟩
    · rw [hP]; exact is_critical_point_inv (by omega) w (σ j) (hw (σ j))
    · rw [hP, eval_div_eq_dualSmaleQuotient w (σ j) (hw (σ j))]
      rw [norm_mul, Complex.norm_ofNat] at hj
      linarith
  · right
    intro z
    have hconst : w = fun _ => 1 := by
      funext k
      have := hconst' (σ.symm k)
      dsimp only [w'] at this
      simpa using this
    rw [hP, hconst]
    have h1 := polyFromInvCrits_const_eval (n := 11) (by omega) (1 : ℂ) one_ne_zero z
    simpa using h1

/-- **INTRINSIC `Polynomial ℂ` DEGREE-11 UNRESTRICTED DISK THEOREM (`δ = 1 / 6`, ZERO BOXES)**:
    For every normalized degree-11 polynomial `P : ℂ[X]` (`P.natDegree = 11`, `P(0) = 0`, `P'(0) = 1`)
    whose critical points `ζ` satisfy `‖ζ⁻¹ - 1‖ ≤ 1 / 6` (no unit-disk restriction), either there
    exists a critical point `ζ` with `1 / 11 < ‖P(ζ) / ζ‖`, or `P(z) = (1 - (1 - c*z)^11) / (11*c)`. -/
theorem degree11_stage0_unrestricted_polynomial (P : ℂ[X])
    (hdeg : P.natDegree = 11) (hP0 : P.eval 0 = 0) (hP'0 : (derivative P).eval 0 = 1)
    (hcrit : ∀ ζ : ℂ, (derivative P).eval ζ = 0 → ‖ζ⁻¹ - 1‖ ≤ (1 / 6 : ℝ)) :
    (∃ ζ : ℂ, (derivative P).eval ζ = 0 ∧ (1 : ℝ) / 11 < ‖P.eval ζ / ζ‖) ∨
      (∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, P.eval z = (1 - (1 - c * z) ^ 11) / (11 * c)) := by
  rcases exists_invCrits_representation (n := 11) (by omega) P hdeg hP0 hP'0 with ⟨w, hw, hP, _⟩
  have hball : ∀ j : Fin 10, ‖w j - 1‖ ≤ (1 / 6 : ℝ) := by
    intro j
    have hroot : (derivative P).eval (w j)⁻¹ = 0 := by
      rw [hP]; exact is_critical_point_inv (by omega) w j (hw j)
    simpa using hcrit (w j)⁻¹ hroot
  have hdich := degree11_unrestricted_disk_ball w hball
  simpa using poly_strict_dichotomy_of_w (n := 11) (by omega) P w hw hP hdich

end DualSmale11
