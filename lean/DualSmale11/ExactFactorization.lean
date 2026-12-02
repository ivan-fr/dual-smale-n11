/-
  DualSmale11/ExactFactorization.lean

  Exact All-Degree (`n ≥ 2`) Factorization & Integral Residual Theory for the
  Dual Smale Mean Value Quotients:

  1. Exact all-`n` shift identity:
       n * Q_j(1 + η) = ∑_{r=0}^{n-1} ((-1)^r / C(n - 1, r)) * e_r(η).

  2. Exact Newton identities for `e_2` and `e_3`, plus the double-counting elementary
     symmetric bound:
       ‖e_r(d)‖ / C(m, r) ≤ ρ^(r - 2) * (V / m)   for 2 ≤ r ≤ m, ∀ k, ‖d k‖ ≤ ρ.

  3. Exact Factorization Identity (ALL `n ≥ 2`, `1 + d_j ≠ 0`):
       n * Q_j(1 + d) = (1 + d_j) * C_n(d) + Δ_{n,j}(d),
     where the `j`-independent central constant is
       C_n(d) := ∑_{r=0}^{n-1} ((-1)^r / C(n - 1, r)) * e_r(d),
     and the exact order-`n` integral residual is
       Δ_{n,j}(d) = n * d_j^2 * ∫ s in (0:ℝ)..1,
         (1 - s) * ∏_{k ≠ j} ((1 - s) * (-d_k) + s * ((d_j - d_k) / (1 + d_j))).

  4. Exact Centered Sum-of-Squares + AM-GM + Closed-Form Antiderivative Bound on `‖Δ_{n,j}(d)‖`.
-/

import DualSmale11.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.MeanInequalities

open scoped BigOperators
open Complex MeasureTheory

namespace DualSmale11

/-! ### Part 1: Exact All-`n` Shift Identity & Beta-Binomial Recurrence -/

/-- Exact all-`N` shift identity for elementary symmetric polynomials:
    `e_m(1 + η) = ∑_{r=0}^{m} C(N - r, m - r) * e_r(η)`. -/
theorem elemSym_one_add (N : ℕ) (η : Fin N → ℂ) :
    ∀ m : ℕ, elemSym N (fun k => 1 + η k) m =
      ∑ r ∈ Finset.range (m + 1), (Nat.choose (N - r) (m - r) : ℂ) * elemSym N η r := by
  induction N with
  | zero =>
    intro m
    cases m with
    | zero => simp [elemSym]
    | succ m =>
      rw [Finset.sum_range_succ']
      simp [elemSym]
  | succ N ih =>
    intro m
    cases m with
    | zero => simp [elemSym]
    | succ m =>
      simp only [elemSym]
      rw [ih (fun i => η i.castSucc) (m + 1), ih (fun i => η i.castSucc) m]
      set η' : Fin N → ℂ := fun i => η i.castSucc
      set a : ℂ := η (Fin.last N)
      symm
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, elemSym_zero_right, mul_one]
      have hsplit_rhs : ∑ s ∈ Finset.range (m + 1),
          (Nat.choose (N + 1 - (s + 1)) (m + 1 - (s + 1)) : ℂ) * elemSym (N + 1) η (s + 1) =
          (∑ s ∈ Finset.range (m + 1), (Nat.choose (N - s) (m - s) : ℂ) * elemSym N η' (s + 1)) +
          a * (∑ s ∈ Finset.range (m + 1), (Nat.choose (N - s) (m - s) : ℂ) * elemSym N η' s) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro s _
        simp only [elemSym]
        rw [show N + 1 - (s + 1) = N - s by omega, show m + 1 - (s + 1) = m - s by omega]; ring
      rw [hsplit_rhs]
      have hmain : (∑ s ∈ Finset.range (m + 1), (Nat.choose (N - s) (m - s) : ℂ) * elemSym N η' (s + 1)) +
            (Nat.choose (N + 1) (m + 1) : ℂ) =
          (∑ r ∈ Finset.range (m + 2), (Nat.choose (N - r) (m + 1 - r) : ℂ) * elemSym N η' r) +
          (∑ r ∈ Finset.range (m + 1), (Nat.choose (N - r) (m - r) : ℂ) * elemSym N η' r) := by
        conv_rhs =>
          rw [Finset.sum_range_succ' (fun r => (Nat.choose (N - r) (m + 1 - r) : ℂ) * elemSym N η' r) (m + 1)]
          rw [Finset.sum_range_succ' (fun r => (Nat.choose (N - r) (m - r) : ℂ) * elemSym N η' r) m]
        simp only [Nat.sub_zero, elemSym_zero_right, mul_one]
        rw [Finset.sum_range_succ (fun s => (Nat.choose (N - s) (m - s) : ℂ) * elemSym N η' (s + 1)) m]
        rw [Finset.sum_range_succ (fun k => (Nat.choose (N - (k + 1)) (m + 1 - (k + 1)) : ℂ) * elemSym N η' (k + 1)) m]
        have hpascal0 : (Nat.choose (N + 1) (m + 1) : ℂ) =
            (Nat.choose N (m + 1) : ℂ) + (Nat.choose N m : ℂ) := by
          have hnat : Nat.choose (N + 1) (m + 1) = Nat.choose N (m + 1) + Nat.choose N m := by
            rw [Nat.choose_succ_succ, add_comm]
          exact_mod_cast hnat
        have hlast_eq : (Nat.choose (N - m) (m - m) : ℂ) * elemSym N η' (m + 1) =
            (Nat.choose (N - (m + 1)) (m + 1 - (m + 1)) : ℂ) * elemSym N η' (m + 1) := by
          simp
        have hmid : ∑ k ∈ Finset.range m, (Nat.choose (N - k) (m - k) : ℂ) * elemSym N η' (k + 1) =
            (∑ k ∈ Finset.range m, (Nat.choose (N - (k + 1)) (m + 1 - (k + 1)) : ℂ) * elemSym N η' (k + 1)) +
            (∑ k ∈ Finset.range m, (Nat.choose (N - (k + 1)) (m - (k + 1)) : ℂ) * elemSym N η' (k + 1)) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro k hk
          have hkm : k < m := Finset.mem_range.mp hk
          by_cases hkN : N < k + 1
          · rw [elemSym_eq_zero_of_lt N η' (k + 1) hkN]; ring
          · have hsub1 : N - k = (N - (k + 1)) + 1 := by omega
            have hsub2 : m - k = (m - (k + 1)) + 1 := by omega
            have hsub3 : m + 1 - (k + 1) = m - k := by omega
            rw [hsub3, hsub1, hsub2]
            have hp : (Nat.choose ((N - (k + 1)) + 1) ((m - (k + 1)) + 1) : ℂ) =
                (Nat.choose (N - (k + 1)) ((m - (k + 1)) + 1) : ℂ) +
                (Nat.choose (N - (k + 1)) (m - (k + 1)) : ℂ) := by
              have hnat : Nat.choose ((N - (k + 1)) + 1) ((m - (k + 1)) + 1) =
                  Nat.choose (N - (k + 1)) ((m - (k + 1)) + 1) +
                  Nat.choose (N - (k + 1)) (m - (k + 1)) := by
                rw [Nat.choose_succ_succ, add_comm]
              exact_mod_cast hnat
            rw [hp]; ring
        linear_combination hpascal0 + hlast_eq + hmid
      linear_combination hmain

private lemma choose_absorb (a b : ℕ) :
    (a + 1) * Nat.choose a b = (b + 1) * Nat.choose (a + 1) (b + 1) := by
  by_cases h : b ≤ a
  · have h1 := Nat.choose_mul_factorial_mul_factorial h
    have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_succ h)
    have hsub : (a + 1) - (b + 1) = a - b := by omega
    rw [hsub, Nat.factorial_succ a, Nat.factorial_succ b] at h2
    have hfac_pos : 0 < Nat.factorial b * Nat.factorial (a - b) := by positivity
    apply Nat.eq_of_mul_eq_mul_right hfac_pos
    calc (a + 1) * Nat.choose a b * (Nat.factorial b * Nat.factorial (a - b))
        = (a + 1) * (Nat.choose a b * Nat.factorial b * Nat.factorial (a - b)) := by ring
      _ = (a + 1) * Nat.factorial a := by rw [h1]
      _ = Nat.choose (a + 1) (b + 1) * ((b + 1) * Nat.factorial b) * Nat.factorial (a - b) := h2.symm
      _ = (b + 1) * Nat.choose (a + 1) (b + 1) * (Nat.factorial b * Nat.factorial (a - b)) := by ring
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]; simp

private lemma beta_sum_zero (M : ℕ) :
    (∑ j ∈ Finset.range (M + 1), ((-1 : ℂ) ^ j / ((j + 1 : ℕ) : ℂ)) * (Nat.choose M j : ℂ)) =
      1 / ((M + 1 : ℕ) : ℂ) := by
  have hm1 : ((M + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M)
  apply mul_left_cancel₀ hm1
  rw [mul_one_div_cancel hm1, Finset.mul_sum]
  have hterm : ∑ j ∈ Finset.range (M + 1),
      ((M + 1 : ℕ) : ℂ) * (((-1 : ℂ) ^ j / ((j + 1 : ℕ) : ℂ)) * (Nat.choose M j : ℂ)) =
      ∑ j ∈ Finset.range (M + 1), (-1 : ℂ) ^ j * (Nat.choose (M + 1) (j + 1) : ℂ) := by
    apply Finset.sum_congr rfl; intro j _
    have hj1 : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    have habs : ((M + 1 : ℕ) : ℂ) * (Nat.choose M j : ℂ) =
        ((j + 1 : ℕ) : ℂ) * (Nat.choose (M + 1) (j + 1) : ℂ) := by
      exact_mod_cast choose_absorb M j
    field_simp [hj1]
    exact habs
  rw [hterm]
  have hbin : (0 : ℂ) = ∑ j ∈ Finset.range (M + 2), (-1 : ℂ) ^ j * (Nat.choose (M + 1) j : ℂ) := by
    have h0 : ((-1 : ℂ) + (1 : ℂ)) ^ (M + 1) = 0 := by norm_num
    rw [add_pow] at h0
    rw [← h0]
    apply Finset.sum_congr rfl; intro j _
    rw [one_pow, mul_one]
  rw [Finset.sum_range_succ'] at hbin
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at hbin
  have hneg : ∑ x ∈ Finset.range (M + 1), (-1 : ℂ) ^ (x + 1) * (Nat.choose (M + 1) (x + 1) : ℂ) =
      -(∑ x ∈ Finset.range (M + 1), (-1 : ℂ) ^ x * (Nat.choose (M + 1) (x + 1) : ℂ)) := by
    rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro x _; rw [pow_succ]; ring
  rw [hneg] at hbin; linear_combination hbin

theorem beta_sum_choose (r : ℕ) : ∀ M : ℕ,
    (∑ j ∈ Finset.range (M + 1), ((-1 : ℂ) ^ (r + j) / ((r + j + 1 : ℕ) : ℂ)) * (Nat.choose M j : ℂ)) =
      (-1 : ℂ) ^ r / (((r + M + 1 : ℕ) : ℂ) * (Nat.choose (r + M) r : ℂ)) := by
  induction r with
  | zero =>
    intro M
    simpa using beta_sum_zero M
  | succ r ih =>
    intro M
    have hrec :
        (∑ j ∈ Finset.range (M + 2), ((-1 : ℂ) ^ (r + j) / ((r + j + 1 : ℕ) : ℂ)) * (Nat.choose (M + 1) j : ℂ)) =
        (∑ j ∈ Finset.range (M + 1), ((-1 : ℂ) ^ (r + j) / ((r + j + 1 : ℕ) : ℂ)) * (Nat.choose M j : ℂ)) +
        (∑ j ∈ Finset.range (M + 1), ((-1 : ℂ) ^ (r + 1 + j) / ((r + 1 + j + 1 : ℕ) : ℂ)) * (Nat.choose M j : ℂ)) := by
      rw [Finset.sum_range_succ' (fun j => ((-1 : ℂ) ^ (r + j) / ((r + j + 1 : ℕ) : ℂ)) * (Nat.choose (M + 1) j : ℂ)) (M + 1)]
      rw [Finset.sum_range_succ' (fun j => ((-1 : ℂ) ^ (r + j) / ((r + j + 1 : ℕ) : ℂ)) * (Nat.choose M j : ℂ)) M]
      rw [Finset.sum_range_succ (fun j => ((-1 : ℂ) ^ (r + (j + 1)) / ((r + (j + 1) + 1 : ℕ) : ℂ)) * (Nat.choose (M + 1) (j + 1) : ℂ)) M]
      rw [Finset.sum_range_succ (fun j => ((-1 : ℂ) ^ (r + 1 + j) / ((r + 1 + j + 1 : ℕ) : ℂ)) * (Nat.choose M j : ℂ)) M]
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one]
      have hmid : ∑ j ∈ Finset.range M,
          ((-1 : ℂ) ^ (r + (j + 1)) / ((r + (j + 1) + 1 : ℕ) : ℂ)) * (Nat.choose (M + 1) (j + 1) : ℂ) =
          (∑ j ∈ Finset.range M, ((-1 : ℂ) ^ (r + (j + 1)) / ((r + (j + 1) + 1 : ℕ) : ℂ)) * (Nat.choose M (j + 1) : ℂ)) +
          (∑ j ∈ Finset.range M, ((-1 : ℂ) ^ (r + 1 + j) / ((r + 1 + j + 1 : ℕ) : ℂ)) * (Nat.choose M j : ℂ)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _
        have hp : (Nat.choose (M + 1) (j + 1) : ℂ) = (Nat.choose M (j + 1) : ℂ) + (Nat.choose M j : ℂ) := by
          have hnat : Nat.choose (M + 1) (j + 1) = Nat.choose M (j + 1) + Nat.choose M j := by
            rw [Nat.choose_succ_succ, add_comm]
          exact_mod_cast hnat
        rw [hp, show r + (j + 1) = r + 1 + j by omega]; ring
      rw [hmid, show r + (M + 1) = r + 1 + M by omega]; ring
    have hS : (∑ j ∈ Finset.range (M + 1), ((-1 : ℂ) ^ (r + 1 + j) / ((r + 1 + j + 1 : ℕ) : ℂ)) * (Nat.choose M j : ℂ)) =
        (-1 : ℂ) ^ r / (((r + (M + 1) + 1 : ℕ) : ℂ) * (Nat.choose (r + (M + 1)) r : ℂ)) -
        (-1 : ℂ) ^ r / (((r + M + 1 : ℕ) : ℂ) * (Nat.choose (r + M) r : ℂ)) := by
      linear_combination -hrec + ih (M + 1) - ih M
    rw [hS]
    have hne2 : ((r + M + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hne3 : ((r + 1 + M + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hc1 : (Nat.choose (r + (M + 1)) r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
    have hc2 : (Nat.choose (r + M) r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
    have hc3 : (Nat.choose (r + 1 + M) (r + 1) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
    have hab1 : ((r + M + 1 : ℕ) : ℂ) * (Nat.choose (r + M) r : ℂ) =
        ((r + 1 : ℕ) : ℂ) * (Nat.choose (r + 1 + M) (r + 1) : ℂ) := by
      have h : (r + M + 1) * Nat.choose (r + M) r = (r + 1) * Nat.choose (r + 1 + M) (r + 1) := by
        simpa [show r + M + 1 = r + 1 + M by omega] using choose_absorb (r + M) r
      exact_mod_cast h
    have hab2 : ((r + M + 1 : ℕ) : ℂ) * (Nat.choose (r + M) r : ℂ) =
        ((M + 1 : ℕ) : ℂ) * (Nat.choose (r + (M + 1)) r : ℂ) := by
      have h := choose_absorb (r + M) M
      have hs1 : Nat.choose (r + M) M = Nat.choose (r + M) r := by
        rw [← Nat.choose_symm (by omega : M ≤ r + M), show r + M - M = r by omega]
      have hs2 : Nat.choose (r + M + 1) (M + 1) = Nat.choose (r + (M + 1)) r := by
        rw [← Nat.choose_symm (by omega : M + 1 ≤ r + M + 1),
          show r + M + 1 - (M + 1) = r by omega, show r + M + 1 = r + (M + 1) by omega]
      rw [hs1, hs2] at h
      exact_mod_cast h
    have hcast_eq : ((r + (M + 1) + 1 : ℕ) : ℂ) = ((r + 1 + M + 1 : ℕ) : ℂ) := by
      congr 1; omega
    have hcast_sum : ((r + 1 + M + 1 : ℕ) : ℂ) = ((r + 1 : ℕ) : ℂ) + ((M + 1 : ℕ) : ℂ) := by
      push_cast; ring
    have hcore : (1 : ℂ) / (((r + 1 + M + 1 : ℕ) : ℂ) * (Nat.choose (r + (M + 1)) r : ℂ)) -
        1 / (((r + M + 1 : ℕ) : ℂ) * (Nat.choose (r + M) r : ℂ)) =
        -1 / (((r + 1 + M + 1 : ℕ) : ℂ) * (Nat.choose (r + 1 + M) (r + 1) : ℂ)) := by
      field_simp [hne3, hne2, hc1, hc2, hc3]
      have hdiff : ((r + M + 1 : ℕ) : ℂ) * (Nat.choose (r + M) r : ℂ) -
          ((r + 1 + M + 1 : ℕ) : ℂ) * (Nat.choose (r + (M + 1)) r : ℂ) =
          -((r + 1 : ℕ) : ℂ) * (Nat.choose (r + (M + 1)) r : ℂ) := by
        rw [hab2, hcast_sum]; ring
      linear_combination (Nat.choose (r + 1 + M) (r + 1) : ℂ) * hdiff +
        (Nat.choose (r + (M + 1)) r : ℂ) * hab1
    rw [hcast_eq, pow_succ]
    linear_combination (-1 : ℂ) ^ r * hcore

/-- **Exact All-`n` Formula for `n * ∑ ((-1)^m / (m+1)) * e_m(1 + η)`**:
    `n * ∑_{m=0}^{n-1} ((-1)^m / (m + 1)) * e_m(1 + η) = ∑_{r=0}^{n-1} ((-1)^r / C(n - 1, r)) * e_r(η)`. -/
theorem n_mul_quotient_one_add {n : ℕ} (hn : 2 ≤ n) (η : Fin (n - 1) → ℂ) :
    (n : ℂ) * (∑ m ∈ Finset.range n, ((-1 : ℂ) ^ m / ((m + 1 : ℕ) : ℂ)) *
        elemSym (n - 1) (fun k => 1 + η k) m) =
      ∑ r ∈ Finset.range n, ((-1 : ℂ) ^ r / (Nat.choose (n - 1) r : ℂ)) * elemSym (n - 1) η r := by
  have h1 : ∑ m ∈ Finset.range n, ((-1 : ℂ) ^ m / ((m + 1 : ℕ) : ℂ)) *
        elemSym (n - 1) (fun k => 1 + η k) m =
      ∑ m ∈ Finset.range n, ∑ r ∈ Finset.range (m + 1),
        ((-1 : ℂ) ^ m / ((m + 1 : ℕ) : ℂ)) * (Nat.choose (n - 1 - r) (m - r) : ℂ) * elemSym (n - 1) η r := by
    apply Finset.sum_congr rfl; intro m _
    rw [elemSym_one_add, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r _; ring
  rw [h1, Finset.mul_sum]
  have hswap : (∑ m ∈ Finset.range n, (n : ℂ) * ∑ r ∈ Finset.range (m + 1),
        ((-1 : ℂ) ^ m / ((m + 1 : ℕ) : ℂ)) * (Nat.choose (n - 1 - r) (m - r) : ℂ) * elemSym (n - 1) η r) =
      ∑ r ∈ Finset.range n,
        ((n : ℂ) * ∑ j ∈ Finset.range (n - 1 - r + 1),
          ((-1 : ℂ) ^ (r + j) / ((r + j + 1 : ℕ) : ℂ)) * (Nat.choose (n - 1 - r) j : ℂ)) *
          elemSym (n - 1) η r := by
    have hL : (∑ m ∈ Finset.range n, (n : ℂ) * ∑ r ∈ Finset.range (m + 1),
          ((-1 : ℂ) ^ m / ((m + 1 : ℕ) : ℂ)) * (Nat.choose (n - 1 - r) (m - r) : ℂ) * elemSym (n - 1) η r) =
        ∑ m ∈ Finset.range n, ∑ r ∈ Finset.range n,
          if r ≤ m then (n : ℂ) * (((-1 : ℂ) ^ m / ((m + 1 : ℕ) : ℂ)) *
            (Nat.choose (n - 1 - r) (m - r) : ℂ) * elemSym (n - 1) η r) else 0 := by
      apply Finset.sum_congr rfl; intro m hm
      have hmn : m < n := Finset.mem_range.mp hm
      rw [Finset.mul_sum, ← Finset.sum_filter]
      apply Finset.sum_congr
      · ext r; simp only [Finset.mem_range, Finset.mem_filter]; omega
      · intro r _; rfl
    rw [hL, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r hr
    have hrn : r < n := Finset.mem_range.mp hr
    rw [Finset.mul_sum, Finset.sum_mul]
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun j _ => r + j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_range, Finset.mem_filter] at hj ⊢; omega
    · intro j1 _ j2 _ h; omega
    · intro m hm; simp only [Finset.mem_filter, Finset.mem_range] at hm
      exact ⟨m - r, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j _; rw [show r + j - r = j by omega]; ring
  rw [hswap]
  apply Finset.sum_congr rfl; intro r hr
  have hrn : r ≤ n - 1 := by have := Finset.mem_range.mp hr; omega
  have hbeta := beta_sum_choose r (n - 1 - r)
  have hadd1 : r + (n - 1 - r) + 1 = n := by omega
  have hadd2 : r + (n - 1 - r) = n - 1 := by omega
  rw [hadd1, hadd2] at hbeta
  rw [hbeta]
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc_ne : (Nat.choose (n - 1) r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hrn))
  congr 1
  field_simp [hn_ne, hc_ne]

/-! ### Part 2: Newton Identities for `e_2`, `e_3` & Elementary Symmetric Double-Counting Bound -/

/-- Exact identity `2 * e_2(v) = (∑ v)^2 - ∑ v^2` for all `N`. -/
theorem two_mul_elemSym_two (N : ℕ) (v : Fin N → ℂ) :
    2 * elemSym N v 2 = (∑ k : Fin N, v k) ^ 2 - ∑ k : Fin N, (v k) ^ 2 := by
  induction N with
  | zero => simp [elemSym]
  | succ N ih =>
    simp only [elemSym, Fin.sum_univ_castSucc, elemSym_one_right]
    have h := ih (fun i => v i.castSucc)
    linear_combination h

/-- Exact Newton identity `6 * e_3(v) = (∑ v)^3 - 3 * (∑ v) * (∑ v^2) + 2 * (∑ v^3)` for all `N`. -/
theorem six_mul_elemSym_three (N : ℕ) (v : Fin N → ℂ) :
    6 * elemSym N v 3 =
      (∑ k : Fin N, v k) ^ 3 - 3 * (∑ k : Fin N, v k) * (∑ k : Fin N, (v k) ^ 2) +
      2 * (∑ k : Fin N, (v k) ^ 3) := by
  induction N with
  | zero => simp [elemSym]
  | succ N ih =>
    simp only [elemSym, Fin.sum_univ_castSucc]
    have h3 := ih (fun i => v i.castSucc)
    have h2 := two_mul_elemSym_two N (fun i => v i.castSucc)
    linear_combination h3 + 3 * v (Fin.last N) * h2

/-- When `∑ k, v k = 0`, `3 * e_3(v) = ∑ k, v_k^3`. -/
theorem three_mul_elemSym_three_of_sum_zero {N : ℕ} (v : Fin N → ℂ)
    (hsum : ∑ k : Fin N, v k = 0) :
    3 * elemSym N v 3 = ∑ k : Fin N, (v k) ^ 3 := by
  have h := six_mul_elemSym_three N v
  rw [hsum] at h
  linear_combination h / 2

/-- Combinatorial expansion of `elemSym` over `r`-element subsets of `Fin m`. -/
theorem elemSym_eq_sum_powersetCard :
    ∀ (m : ℕ) (v : Fin m → ℂ) (r : ℕ),
      elemSym m v r = ∑ s ∈ (Finset.univ : Finset (Fin m)).powersetCard r, ∏ k ∈ s, v k := by
  intro m
  induction m with
  | zero =>
    intro v r
    cases r with
    | zero => simp [elemSym]
    | succ r =>
      have hemp : (Finset.univ : Finset (Fin 0)).powersetCard (r + 1) = ∅ := by
        ext s; simp only [Finset.mem_powersetCard, Finset.notMem_empty, iff_false, not_and]
        intro hs hcard
        have hle := Finset.card_le_card hs
        rw [hcard] at hle
        simp at hle
      rw [hemp, Finset.sum_empty]; rfl
  | succ m ih =>
    intro v r
    cases r with
    | zero => simp [elemSym]
    | succ r =>
      simp only [elemSym]
      rw [← Finset.sum_filter_add_sum_filter_not ((Finset.univ : Finset (Fin (m + 1))).powersetCard (r + 1))
        (fun s => Fin.last m ∈ s)]
      conv_rhs => rw [add_comm]
      congr 1
      · -- Subsets NOT containing `Fin.last m` biject with `powersetCard (r + 1) (Fin m)`:
        rw [ih (fun i => v i.castSucc) (r + 1)]
        refine Finset.sum_bij (fun s _ => s.map Fin.castSuccEmb) ?_ ?_ ?_ ?_
        · intro s hs
          rcases Finset.mem_powersetCard.mp hs with ⟨_, hcard⟩
          rw [Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨⟨Finset.subset_univ _, by rw [Finset.card_map, hcard]⟩, ?_⟩
          simp only [Finset.mem_map, not_exists, not_and]
          intro i _ hi; exact Fin.castSucc_ne_last i hi
        · intro s₁ _ s₂ _ hEq
          exact Finset.map_injective Fin.castSuccEmb hEq
        · intro t ht
          rcases Finset.mem_filter.mp ht with ⟨htp, hnm⟩
          have hcard : t.card = r + 1 := (Finset.mem_powersetCard.mp htp).2
          set s : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => i.castSucc ∈ t)
          have hmap : s.map Fin.castSuccEmb = t := by
            ext x
            simp only [Finset.mem_map, s, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨i, hi, rfl⟩; exact hi
            · intro hx
              refine Fin.lastCases (fun h => absurd h hnm) (fun i hi => ⟨i, hi, rfl⟩) x hx
          refine ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, hmap⟩
          have := congrArg Finset.card hmap
          rwa [Finset.card_map, hcard] at this
        · intro s _; simp [Finset.prod_map]
      · -- Subsets CONTAINING `Fin.last m` biject with `powersetCard r (Fin m)`:
        rw [ih (fun i => v i.castSucc) r, Finset.mul_sum]
        refine Finset.sum_bij (fun s _ => insert (Fin.last m) (s.map Fin.castSuccEmb)) ?_ ?_ ?_ ?_
        · intro s hs
          rcases Finset.mem_powersetCard.mp hs with ⟨_, hcard⟩
          have hnm : Fin.last m ∉ s.map Fin.castSuccEmb := by
            simp only [Finset.mem_map, not_exists, not_and]
            intro i _ hi; exact Fin.castSucc_ne_last i hi
          rw [Finset.mem_filter, Finset.mem_powersetCard]
          exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hnm, Finset.card_map, hcard]⟩,
            Finset.mem_insert_self _ _⟩
        · intro s₁ _ s₂ _ hEq
          have hnm1 : Fin.last m ∉ s₁.map Fin.castSuccEmb := by
            simp only [Finset.mem_map, not_exists, not_and]
            intro i _ hi; exact Fin.castSucc_ne_last i hi
          have hnm2 : Fin.last m ∉ s₂.map Fin.castSuccEmb := by
            simp only [Finset.mem_map, not_exists, not_and]
            intro i _ hi; exact Fin.castSucc_ne_last i hi
          have herase := congrArg (fun u => u.erase (Fin.last m)) hEq
          rw [Finset.erase_insert hnm1, Finset.erase_insert hnm2] at herase
          exact Finset.map_injective Fin.castSuccEmb herase
        · intro t ht
          rcases Finset.mem_filter.mp ht with ⟨htp, hmem⟩
          have hcard : t.card = r + 1 := (Finset.mem_powersetCard.mp htp).2
          set s : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => i.castSucc ∈ t)
          have hmap_ins : insert (Fin.last m) (s.map Fin.castSuccEmb) = t := by
            ext x
            simp only [Finset.mem_insert, Finset.mem_map, s, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro (rfl | ⟨i, hi, rfl⟩); exact hmem; exact hi
            · intro hx
              refine Fin.lastCases (fun _ => Or.inl rfl) (fun i hi => Or.inr ⟨i, hi, rfl⟩) x hx
          have hnm : Fin.last m ∉ s.map Fin.castSuccEmb := by
            simp only [Finset.mem_map, not_exists, not_and]
            intro i _ hi; exact Fin.castSucc_ne_last i hi
          refine ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, hmap_ins⟩
          have := congrArg Finset.card hmap_ins
          rw [Finset.card_insert_of_notMem hnm, Finset.card_map, hcard] at this
          omega
        · intro s _
          have hnm : Fin.last m ∉ s.map Fin.castSuccEmb := by
            simp only [Finset.mem_map, not_exists, not_and]
            intro i _ hi; exact Fin.castSucc_ne_last i hi
          rw [Finset.prod_insert hnm, Finset.prod_map]
          rfl

private lemma prod_le_pow_of_le {ι : Type*} (s : Finset ι) (a : ι → ℝ) {ρ : ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ a i) (hρ : ∀ i ∈ s, a i ≤ ρ) :
    ∏ i ∈ s, a i ≤ ρ ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx, pow_succ']
    have h1 : a x ≤ ρ := hρ x (Finset.mem_insert_self x t)
    have h1_nn : 0 ≤ a x := h0 x (Finset.mem_insert_self x t)
    have h2 : ∏ i ∈ t, a i ≤ ρ ^ t.card :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => hρ i (Finset.mem_insert_of_mem hi))
    have h2_nn : 0 ≤ ∏ i ∈ t, a i :=
      Finset.prod_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
    have hρ_nn : 0 ≤ ρ := le_trans h1_nn h1
    exact mul_le_mul h1 h2 h2_nn hρ_nn

/-- Integer binomial identity `r * (r - 1) * C(m, r) = m * (m - 1) * C(m - 2, r - 2)` for `2 ≤ r ≤ m`. -/
private lemma mul_choose_sub_two {m r : ℕ} (hr : 2 ≤ r) (hrm : r ≤ m) :
    r * (r - 1) * Nat.choose m r = m * (m - 1) * Nat.choose (m - 2) (r - 2) := by
  have h1 := choose_absorb (m - 1) (r - 1)
  have h2 := choose_absorb (m - 2) (r - 2)
  have hm1 : m - 1 + 1 = m := by omega
  have hr1 : r - 1 + 1 = r := by omega
  have hm2 : m - 2 + 1 = m - 1 := by omega
  have hr2 : r - 2 + 1 = r - 1 := by omega
  rw [hm1, hr1] at h1
  rw [hm2, hr2] at h2
  nlinarith

/-- **Elementary Double-Counting Bound for `elemSym`**:
    For `2 ≤ r ≤ m`, `ρ ≥ 0`, and `∀ k : Fin m, ‖d k‖ ≤ ρ`:
      `‖elemSym m d r‖ / C(m, r) ≤ ρ ^ (r - 2) * ((∑ k : Fin m, ‖d k‖ ^ 2) / m)`. -/
theorem norm_elemSym_div_choose_le {m r : ℕ} (hr : 2 ≤ r) (hrm : r ≤ m)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (d : Fin m → ℂ) (hd : ∀ k, ‖d k‖ ≤ ρ) :
    ‖elemSym m d r‖ / (Nat.choose m r : ℝ) ≤ ρ ^ (r - 2) * ((∑ k : Fin m, ‖d k‖ ^ 2) / (m : ℝ)) := by
  set a : Fin m → ℝ := fun k => ‖d k‖
  have ha_nn : ∀ k, 0 ≤ a k := fun k => norm_nonneg (d k)
  have ha_le : ∀ k, a k ≤ ρ := hd
  have hnorm_le : ‖elemSym m d r‖ ≤
      ∑ s ∈ (Finset.univ : Finset (Fin m)).powersetCard r, ∏ k ∈ s, a k := by
    rw [elemSym_eq_sum_powersetCard]
    calc ‖∑ s ∈ (Finset.univ : Finset (Fin m)).powersetCard r, ∏ k ∈ s, d k‖
        ≤ ∑ s ∈ (Finset.univ : Finset (Fin m)).powersetCard r, ‖∏ k ∈ s, d k‖ := norm_sum_le _ _
      _ = ∑ s ∈ (Finset.univ : Finset (Fin m)).powersetCard r, ∏ k ∈ s, a k := by
          apply Finset.sum_congr rfl; intro s _; rw [norm_prod]
  -- For each `r`-subset `s`, average over all `r*(r-1)` ordered distinct pairs `(i, j) ∈ s.offDiag`:
  have hper_s : ∀ s ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
      ((r * (r - 1) : ℕ) : ℝ) * (∏ k ∈ s, a k) ≤
        ρ ^ (r - 2) * ∑ p ∈ s.offDiag, a p.1 * a p.2 := by
    intro s hs
    have hcard : s.card = r := (Finset.mem_powersetCard.mp hs).2
    have hoff_card : s.offDiag.card = r * (r - 1) := by
      rw [Finset.offDiag_card, hcard]
      cases r with
      | zero => simp
      | succ k => rw [Nat.mul_succ, Nat.add_sub_cancel]; simp
    rw [← hoff_card, ← nsmul_eq_mul, ← Finset.sum_const, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    rcases Finset.mem_offDiag.mp hp with ⟨h1, h2, hne⟩
    have h2' : p.2 ∈ s.erase p.1 := Finset.mem_erase.mpr ⟨hne.symm, h2⟩
    have hprod_split : ∏ k ∈ s, a k = a p.1 * a p.2 * ∏ k ∈ (s.erase p.1).erase p.2, a k := by
      rw [← Finset.mul_prod_erase s a h1, ← Finset.mul_prod_erase (s.erase p.1) a h2']
      ring
    have hrem_card : ((s.erase p.1).erase p.2).card = r - 2 := by
      rw [Finset.card_erase_of_mem h2', Finset.card_erase_of_mem h1, hcard]
      omega
    have hrem_le : ∏ k ∈ (s.erase p.1).erase p.2, a k ≤ ρ ^ (r - 2) := by
      rw [← hrem_card]
      exact prod_le_pow_of_le _ a (fun k _ => ha_nn k) (fun k _ => ha_le k)
    rw [hprod_split]
    have h12_nn : 0 ≤ a p.1 * a p.2 := mul_nonneg (ha_nn p.1) (ha_nn p.2)
    nlinarith
  -- Sum over `s ∈ powersetCard r univ` and swap the double sum:
  have hsum_step : ((r * (r - 1) : ℕ) : ℝ) *
        (∑ s ∈ (Finset.univ : Finset (Fin m)).powersetCard r, ∏ k ∈ s, a k) ≤
      ρ ^ (r - 2) * ((Nat.choose (m - 2) (r - 2) : ℕ) : ℝ) *
        (∑ p ∈ (Finset.univ : Finset (Fin m)).offDiag, a p.1 * a p.2) := by
    rw [Finset.mul_sum]
    calc ∑ s ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
            ((r * (r - 1) : ℕ) : ℝ) * (∏ k ∈ s, a k)
        ≤ ∑ s ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
            ρ ^ (r - 2) * ∑ p ∈ s.offDiag, a p.1 * a p.2 :=
          Finset.sum_le_sum hper_s
      _ = ρ ^ (r - 2) * ∑ s ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
            ∑ p ∈ s.offDiag, a p.1 * a p.2 := by rw [← Finset.mul_sum]
      _ = ρ ^ (r - 2) * ((Nat.choose (m - 2) (r - 2) : ℕ) : ℝ) *
            (∑ p ∈ (Finset.univ : Finset (Fin m)).offDiag, a p.1 * a p.2) := by
          rw [mul_assoc]; congr 1
          have hdouble :
              (∑ s ∈ (Finset.univ : Finset (Fin m)).powersetCard r, ∑ p ∈ s.offDiag, a p.1 * a p.2) =
              ∑ p ∈ (Finset.univ : Finset (Fin m)).offDiag,
                (((Finset.univ : Finset (Fin m)).powersetCard r).filter (fun s => p.1 ∈ s ∧ p.2 ∈ s)).card •
                  (a p.1 * a p.2) := by
            have h1 : ∀ s ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
                (∑ p ∈ s.offDiag, a p.1 * a p.2) =
                ∑ p ∈ (Finset.univ : Finset (Fin m)).offDiag,
                  if p.1 ∈ s ∧ p.2 ∈ s then a p.1 * a p.2 else 0 := by
              intro s _
              rw [← Finset.sum_filter]
              apply Finset.sum_congr
              · ext p; simp only [Finset.mem_offDiag, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
              · intro _ _; rfl
            rw [Finset.sum_congr rfl h1, Finset.sum_comm]
            apply Finset.sum_congr rfl; intro p _
            rw [← Finset.sum_filter, Finset.sum_const]
          rw [hdouble, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro p hp
          rcases Finset.mem_offDiag.mp hp with ⟨_, _, hne⟩
          have hfilt_card :
              (((Finset.univ : Finset (Fin m)).powersetCard r).filter (fun s => p.1 ∈ s ∧ p.2 ∈ s)).card =
                Nat.choose (m - 2) (r - 2) := by
            set U : Finset (Fin m) := ((Finset.univ : Finset (Fin m)).erase p.1).erase p.2
            have hU_card : U.card = m - 2 := by
              have h2mem : p.2 ∈ (Finset.univ : Finset (Fin m)).erase p.1 :=
                Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ p.2⟩
              rw [Finset.card_erase_of_mem h2mem, Finset.card_erase_of_mem (Finset.mem_univ p.1),
                  Finset.card_univ, Fintype.card_fin]
              omega
            have hbij :
                (((Finset.univ : Finset (Fin m)).powersetCard r).filter (fun s => p.1 ∈ s ∧ p.2 ∈ s)).card =
                  (U.powersetCard (r - 2)).card := by
              refine Finset.card_bij (fun s _ => (s.erase p.1).erase p.2) ?_ ?_ ?_
              · intro s hs
                rcases Finset.mem_filter.mp hs with ⟨hsp, h1s, h2s⟩
                have hcard_s : s.card = r := (Finset.mem_powersetCard.mp hsp).2
                rw [Finset.mem_powersetCard]
                refine ⟨?_, ?_⟩
                · intro x hx
                  have hx1 : x ≠ p.2 := (Finset.mem_erase.mp hx).1
                  have hx2 : x ≠ p.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
                  exact Finset.mem_erase.mpr ⟨hx1, Finset.mem_erase.mpr ⟨hx2, Finset.mem_univ x⟩⟩
                · have h2s' : p.2 ∈ s.erase p.1 := Finset.mem_erase.mpr ⟨hne.symm, h2s⟩
                  rw [Finset.card_erase_of_mem h2s', Finset.card_erase_of_mem h1s, hcard_s]
                  omega
              · intro s₁ hs₁ s₂ hs₂ hEq
                rcases Finset.mem_filter.mp hs₁ with ⟨_, h1_1, h2_1⟩
                rcases Finset.mem_filter.mp hs₂ with ⟨_, h1_2, h2_2⟩
                ext x
                by_cases hx1 : x = p.1
                · subst hx1; exact ⟨fun _ => h1_2, fun _ => h1_1⟩
                · by_cases hx2 : x = p.2
                  · subst hx2; exact ⟨fun _ => h2_2, fun _ => h2_1⟩
                  · have := Finset.ext_iff.mp hEq x
                    simpa [Finset.mem_erase, hx1, hx2] using this
              · intro t ht
                rcases Finset.mem_powersetCard.mp ht with ⟨htU, htcard⟩
                have h1nt : p.1 ∉ t := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (htU h)).2).1 rfl
                have h2nt : p.2 ∉ t := fun h => (Finset.mem_erase.mp (htU h)).1 rfl
                refine ⟨insert p.1 (insert p.2 t), ?_, ?_⟩
                · rw [Finset.mem_filter, Finset.mem_powersetCard]
                  refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self _ _,
                    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
                  have h1ni : p.1 ∉ insert p.2 t := by
                    simp only [Finset.mem_insert, not_or]; exact ⟨hne, h1nt⟩
                  rw [Finset.card_insert_of_notMem h1ni, Finset.card_insert_of_notMem h2nt, htcard]
                  omega
                · have h1ni : p.1 ∉ insert p.2 t := by
                    simp only [Finset.mem_insert, not_or]; exact ⟨hne, h1nt⟩
                  rw [Finset.erase_insert h1ni, Finset.erase_insert h2nt]
            rw [hbij, Finset.card_powersetCard, hU_card]
          rw [hfilt_card, nsmul_eq_mul]
  -- Bound `∑_{i ≠ j} a_i * a_j ≤ (m - 1) * ∑_k a_k^2` via `2 a_i a_j ≤ a_i^2 + a_j^2`:
  have hoff_le : ∑ p ∈ (Finset.univ : Finset (Fin m)).offDiag, a p.1 * a p.2 ≤
      ((m - 1 : ℕ) : ℝ) * ∑ k : Fin m, (a k) ^ 2 := by
    have h2le : 2 * ∑ p ∈ (Finset.univ : Finset (Fin m)).offDiag, a p.1 * a p.2 ≤
        ∑ p ∈ (Finset.univ : Finset (Fin m)).offDiag, ((a p.1) ^ 2 + (a p.2) ^ 2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro p _
      nlinarith [sq_nonneg (a p.1 - a p.2)]
    have hsum_sq : ∑ p ∈ (Finset.univ : Finset (Fin m)).offDiag, ((a p.1) ^ 2 + (a p.2) ^ 2) =
        2 * (((m - 1 : ℕ) : ℝ) * ∑ k : Fin m, (a k) ^ 2) := by
      have hsplit : ∑ p ∈ (Finset.univ : Finset (Fin m)).offDiag, ((a p.1) ^ 2 + (a p.2) ^ 2) =
          (∑ p ∈ (Finset.univ : Finset (Fin m)).offDiag, (a p.1) ^ 2) +
          (∑ p ∈ (Finset.univ : Finset (Fin m)).offDiag, (a p.2) ^ 2) := Finset.sum_add_distrib
      have hfirst : ∑ p ∈ (Finset.univ : Finset (Fin m)).offDiag, (a p.1) ^ 2 =
          ((m - 1 : ℕ) : ℝ) * ∑ k : Fin m, (a k) ^ 2 := by
        have hoff_eq : (Finset.univ : Finset (Fin m)).offDiag =
            ((Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin m))).filter (fun p => p.1 ≠ p.2) := by
          ext p; simp [Finset.mem_offDiag]
        rw [hoff_eq, Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        rw [← Finset.sum_filter]
        have hfilt : (Finset.univ.filter (fun j : Fin m => i ≠ j)) = Finset.univ.erase i := by
          ext j; simp [Finset.mem_erase, ne_comm]
        rw [hfilt]
        dsimp only
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsecond : ∑ p ∈ (Finset.univ : Finset (Fin m)).offDiag, (a p.2) ^ 2 =
          ((m - 1 : ℕ) : ℝ) * ∑ k : Fin m, (a k) ^ 2 := by
        have hswap : ∑ p ∈ (Finset.univ : Finset (Fin m)).offDiag, (a p.2) ^ 2 =
            ∑ p ∈ (Finset.univ : Finset (Fin m)).offDiag, (a p.1) ^ 2 := by
          refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
          · intro p hp; rcases Finset.mem_offDiag.mp hp with ⟨h1, h2, hne⟩
            exact Finset.mem_offDiag.mpr ⟨h2, h1, hne.symm⟩
          · intro p₁ _ p₂ _ h
            exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
          · intro p hp; rcases Finset.mem_offDiag.mp hp with ⟨h1, h2, hne⟩
            exact ⟨(p.2, p.1), Finset.mem_offDiag.mpr ⟨h2, h1, hne.symm⟩, rfl⟩
          · intro _ _; rfl
        rw [hswap, hfirst]
      rw [hsplit, hfirst, hsecond]; ring
    linarith
  -- Combine with `r * (r - 1) * C(m, r) = m * (m - 1) * C(m - 2, r - 2)`:
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hc_pos : (0 : ℝ) < (Nat.choose m r : ℝ) := by exact_mod_cast Nat.choose_pos hrm
  have hrr_pos : (0 : ℝ) < ((r * (r - 1) : ℕ) : ℝ) := by
    have : 0 < r * (r - 1) := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  have hcomb : ((r * (r - 1) : ℕ) : ℝ) * ‖elemSym m d r‖ ≤
      ρ ^ (r - 2) * ((Nat.choose (m - 2) (r - 2) : ℕ) : ℝ) *
        (((m - 1 : ℕ) : ℝ) * ∑ k : Fin m, (a k) ^ 2) := by
    have hfac_nn : 0 ≤ ρ ^ (r - 2) * ((Nat.choose (m - 2) (r - 2) : ℕ) : ℝ) := by positivity
    calc ((r * (r - 1) : ℕ) : ℝ) * ‖elemSym m d r‖
        ≤ ((r * (r - 1) : ℕ) : ℝ) *
            (∑ s ∈ (Finset.univ : Finset (Fin m)).powersetCard r, ∏ k ∈ s, a k) :=
          mul_le_mul_of_nonneg_left hnorm_le (le_of_lt hrr_pos)
      _ ≤ ρ ^ (r - 2) * ((Nat.choose (m - 2) (r - 2) : ℕ) : ℝ) *
            (∑ p ∈ (Finset.univ : Finset (Fin m)).offDiag, a p.1 * a p.2) := hsum_step
      _ ≤ ρ ^ (r - 2) * ((Nat.choose (m - 2) (r - 2) : ℕ) : ℝ) *
            (((m - 1 : ℕ) : ℝ) * ∑ k : Fin m, (a k) ^ 2) :=
          mul_le_mul_of_nonneg_left hoff_le hfac_nn
  have hbin_eq : ((r * (r - 1) : ℕ) : ℝ) * (Nat.choose m r : ℝ) =
      (m : ℝ) * ((m - 1 : ℕ) : ℝ) * ((Nat.choose (m - 2) (r - 2) : ℕ) : ℝ) := by
    have hnat := mul_choose_sub_two hr hrm
    exact_mod_cast hnat
  rw [div_le_iff₀ hc_pos]
  have hmul : ((r * (r - 1) : ℕ) : ℝ) * ‖elemSym m d r‖ ≤
      ((r * (r - 1) : ℕ) : ℝ) * (ρ ^ (r - 2) * ((∑ k : Fin m, (a k) ^ 2) / (m : ℝ)) * (Nat.choose m r : ℝ)) := by
    have hrhs_eq :
        ((r * (r - 1) : ℕ) : ℝ) * (ρ ^ (r - 2) * ((∑ k : Fin m, (a k) ^ 2) / (m : ℝ)) * (Nat.choose m r : ℝ)) =
        ρ ^ (r - 2) * ((Nat.choose (m - 2) (r - 2) : ℕ) : ℝ) *
          (((m - 1 : ℕ) : ℝ) * ∑ k : Fin m, (a k) ^ 2) := by
      have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
      calc ((r * (r - 1) : ℕ) : ℝ) * (ρ ^ (r - 2) * ((∑ k : Fin m, (a k) ^ 2) / (m : ℝ)) * (Nat.choose m r : ℝ))
          = (((r * (r - 1) : ℕ) : ℝ) * (Nat.choose m r : ℝ)) * (ρ ^ (r - 2) * ((∑ k : Fin m, (a k) ^ 2) / (m : ℝ))) := by ring
        _ = ((m : ℝ) * ((m - 1 : ℕ) : ℝ) * ((Nat.choose (m - 2) (r - 2) : ℕ) : ℝ)) *
              (ρ ^ (r - 2) * ((∑ k : Fin m, (a k) ^ 2) / (m : ℝ))) := by rw [hbin_eq]
        _ = ρ ^ (r - 2) * ((Nat.choose (m - 2) (r - 2) : ℕ) : ℝ) *
              (((m - 1 : ℕ) : ℝ) * ∑ k : Fin m, (a k) ^ 2) := by field_simp [hm_ne]
    rw [hrhs_eq]
    exact hcomb
  exact le_of_mul_le_mul_left hmul hrr_pos

/-! ### Part 3: Exact Factorization Identity & Order-`n` Integral Residual -/

/-- The `j`-independent central constant
    `C_n(d) := ∑_{r=0}^{n-1} ((-1)^r / C(n - 1, r)) * e_r(d)`. -/
noncomputable def centralConst (n : ℕ) (d : Fin (n - 1) → ℂ) : ℂ :=
  ∑ r ∈ Finset.range n, ((-1 : ℂ) ^ r / (Nat.choose (n - 1) r : ℂ)) * elemSym (n - 1) d r

/-- The exact residual `Δ_{n,j}(d) := n * Q_j(1 + d) - (1 + d_j) * C_n(d)`. -/
noncomputable def quotientResidual (n : ℕ) (d : Fin (n - 1) → ℂ) (j : Fin (n - 1)) : ℂ :=
  (n : ℂ) * dualSmaleQuotient n (fun k => 1 + d k) j - (1 + d j) * centralConst n d

/-- **EXACT ALL-`n` FACTORIZATION INTEGRAL THEOREM**:
    For EVERY `n ≥ 2`, `d : Fin (n - 1) → ℂ`, and `j : Fin (n - 1)` with `1 + d j ≠ 0`:
      `Δ_{n,j}(d) = n * d_j^2 * ∫ s in (0:ℝ)..1, (1 - s) * ∏_{k ≠ j} ((1 - s) * (-d_k) + s * ((d_j - d_k) / (1 + d_j)))`. -/
theorem exact_factorization_integral {n : ℕ} (hn : 2 ≤ n) (d : Fin (n - 1) → ℂ)
    (j : Fin (n - 1)) (hwj : 1 + d j ≠ 0) :
    quotientResidual n d j =
      (n : ℂ) * (d j) ^ 2 *
        ∫ s in (0 : ℝ)..1,
          ((1 - (s : ℂ)) *
            ∏ k ∈ Finset.univ.erase j,
              ((1 - (s : ℂ)) * (-d k) + (s : ℂ) * ((d j - d k) / (1 + d j)))) := by
  set w : Fin (n - 1) → ℂ := fun k => 1 + d k
  have hwj' : w j ≠ 0 := hwj
  set c : ℂ := d j / w j
  let g : ℝ → ℂ := fun s => 1 - (s : ℂ) * c
  let F : ℝ → ℂ := fun s =>
    ∑ k ∈ Finset.range n, ((-1 : ℂ) ^ k / ((k + 1 : ℕ) : ℂ)) * elemSym (n - 1) w k * (g s) ^ (k + 1)
  let F' : ℝ → ℂ := fun s =>
    (-c) * ∏ k : Fin (n - 1), (1 - w k * g s)
  -- Derivative of `F` along `s ∈ ℝ`:
  have hderiv : ∀ s : ℝ, HasDerivAt F (F' s) s := by
    intro s
    have hg : HasDerivAt g (-c) s := by
      have hof : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) s := by
        convert Complex.ofRealCLM.hasDerivAt (x := s) using 1
        rw [Complex.ofRealCLM_apply]
        norm_num
      have hmul : HasDerivAt (fun x : ℝ => (x : ℂ) * c) c s := by
        convert hof.mul_const c using 1
        ring
      convert (hasDerivAt_const s (1 : ℂ)).sub hmul using 1
      ring
    have hterm : ∀ k ∈ Finset.range n,
        HasDerivAt
          (fun x : ℝ => ((-1 : ℂ) ^ k / ((k + 1 : ℕ) : ℂ)) * elemSym (n - 1) w k * (g x) ^ (k + 1))
          (((-1 : ℂ) ^ k * elemSym (n - 1) w k * (g s) ^ k) * (-c)) s := by
      intro k _
      have hpow : HasDerivAt (fun x : ℝ => (g x) ^ (k + 1))
          (((k + 1 : ℕ) : ℂ) * (g s) ^ k * (-c)) s := by
        convert hg.pow (k + 1) using 1
        simp
      have hcm := hpow.const_mul (((-1 : ℂ) ^ k / ((k + 1 : ℕ) : ℂ)) * elemSym (n - 1) w k)
      have hcast_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      convert hcm using 1
      field_simp [hcast_ne]
    have hsum : HasDerivAt F
        (∑ k ∈ Finset.range n, ((-1 : ℂ) ^ k * elemSym (n - 1) w k * (g s) ^ k) * (-c)) s :=
      HasDerivAt.fun_sum hterm
    convert hsum using 1
    dsimp only [F']
    rw [← Finset.sum_mul, prod_one_sub_eq_sum_elemSym, show n - 1 + 1 = n by omega]
    ring
  have hcont : Continuous F' := by
    dsimp only [F', g]
    fun_prop
  have hftc : ∫ s in (0 : ℝ)..1, F' s = F 1 - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s) (hcont.intervalIntegrable 0 1)
  -- Evaluate `F 0` and `F 1`:
  have hF0 : (n : ℂ) * F 0 = centralConst n d := by
    have hg0 : g 0 = 1 := by simp [g]
    dsimp only [F, centralConst]
    simp only [hg0, one_pow, mul_one]
    exact n_mul_quotient_one_add hn d
  have hF1 : w j * F 1 = dualSmaleQuotient n w j := by
    have hg1 : g 1 = (w j)⁻¹ := by
      dsimp only [g, c, w]
      simp only [Complex.ofReal_one, one_mul]
      field_simp [hwj]
      ring
    dsimp only [F, dualSmaleQuotient]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    rw [hg1]
    have hscale : elemSym (n - 1) (fun i => w i / w j) k = elemSym (n - 1) w k * ((w j)⁻¹) ^ k := by
      have : (fun i => w i / w j) = (fun i => w i * (w j)⁻¹) := by ext i; rw [div_eq_mul_inv]
      rw [this, elemSym_mul_scale]
    rw [hscale, pow_succ']
    field_simp [hwj']
  -- Simplify `n * w j * (F 1 - F 0) = quotientResidual n d j`:
  have hres_eq : quotientResidual n d j = (n : ℂ) * w j * (F 1 - F 0) := by
    dsimp only [quotientResidual]
    have hF1' : (1 + d j) * F 1 = dualSmaleQuotient n (fun k => 1 + d k) j := hF1
    dsimp only [w]
    linear_combination (n : ℂ) * hF1' - (1 + d j) * hF0
  rw [hres_eq, ← hftc, ← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only [F', g, c]
  have hfactor : ∀ k : Fin (n - 1),
      1 - w k * (1 - (s : ℂ) * (d j / w j)) =
        (1 - (s : ℂ)) * (-d k) + (s : ℂ) * ((d j - d k) / (1 + d j)) := by
    intro k
    dsimp only [w]
    have hnum : (1 - (s : ℂ)) * (-d k) * (1 + d j) + (s : ℂ) * (d j - d k) =
        (1 - (1 + d k) * (1 - (s : ℂ) * (d j / (1 + d j)))) * (1 + d j) := by
      have hdiv : (d j / (1 + d j)) * (1 + d j) = d j := div_mul_cancel₀ _ hwj
      linear_combination (1 + d k) * (s : ℂ) * hdiv
    apply mul_right_cancel₀ hwj
    calc (1 - (1 + d k) * (1 - (s : ℂ) * (d j / (1 + d j)))) * (1 + d j)
        = (1 - (s : ℂ)) * (-d k) * (1 + d j) + (s : ℂ) * (d j - d k) := hnum.symm
      _ = ((1 - (s : ℂ)) * (-d k) + (s : ℂ) * ((d j - d k) / (1 + d j))) * (1 + d j) := by
          rw [add_mul, mul_assoc, div_mul_cancel₀ _ hwj]
  have hfactor_j : 1 - w j * (1 - (s : ℂ) * (d j / w j)) = -(1 - (s : ℂ)) * d j := by
    dsimp only [w]
    have hdiv : (1 + d j) * (d j / (1 + d j)) = d j := mul_div_cancel₀ _ hwj
    linear_combination (s : ℂ) * hdiv
  rw [← Finset.mul_prod_erase Finset.univ (fun k => 1 - w k * (1 - (s : ℂ) * (d j / w j))) (Finset.mem_univ j)]
  rw [hfactor_j]
  have hprod_eq : ∏ k ∈ Finset.univ.erase j, (1 - w k * (1 - (s : ℂ) * (d j / w j))) =
      ∏ k ∈ Finset.univ.erase j, ((1 - (s : ℂ)) * (-d k) + (s : ℂ) * ((d j - d k) / (1 + d j))) := by
    apply Finset.prod_congr rfl; intro k _; exact hfactor k
  rw [hprod_eq]
  set P : ℂ := ∏ k ∈ Finset.univ.erase j, ((1 - (s : ℂ)) * (-d k) + (s : ℂ) * ((d j - d k) / (1 + d j)))
  have hdiv : w j * (d j / w j) = d j := mul_div_cancel₀ _ hwj'
  linear_combination -(n : ℂ) * (1 - (s : ℂ)) * d j * P * hdiv

/-! ### Part 4: Exact Sum-of-Squares + AM-GM + Antiderivative Bound on `‖Δ_{n,j}(d)‖` -/

/-- Exact centered sum-of-squares identity along the interpolation segment `s ∈ [0, 1]`. -/
lemma sum_erase_interp_norm_sq {m : ℕ} (d : Fin m → ℂ) (hsum : ∑ k : Fin m, d k = 0)
    (j : Fin m) (hwj : 1 + d j ≠ 0) (s : ℝ) :
    ∑ k ∈ Finset.univ.erase j,
        ‖(1 - (s : ℂ)) * (-d k) + (s : ℂ) * ((d j - d k) / (1 + d j))‖ ^ 2 =
      ((m : ℝ) * s ^ 2 * ‖d j‖ ^ 2 +
        ‖1 + ((1 - s : ℝ) : ℂ) * d j‖ ^ 2 * (∑ k : Fin m, ‖d k‖ ^ 2)) / ‖1 + d j‖ ^ 2 -
      (1 - s) ^ 2 * ‖d j‖ ^ 2 := by
  set wj : ℂ := 1 + d j
  set a : ℂ := (s : ℂ) * d j
  set b : ℂ := 1 + ((1 - s : ℝ) : ℂ) * d j
  have hrewrite : ∀ k : Fin m,
      (1 - (s : ℂ)) * (-d k) + (s : ℂ) * ((d j - d k) / (1 + d j)) = (a - b * d k) / wj := by
    intro k
    dsimp only [a, b, wj]
    apply mul_right_cancel₀ hwj
    rw [div_mul_cancel₀ _ hwj, add_mul, mul_assoc, div_mul_cancel₀ _ hwj]
    push_cast; ring
  have hkj : ‖(1 - (s : ℂ)) * (-d j) + (s : ℂ) * ((d j - d j) / (1 + d j))‖ ^ 2 =
      (1 - s) ^ 2 * ‖d j‖ ^ 2 := by
    have : (1 - (s : ℂ)) * (-d j) + (s : ℂ) * ((d j - d j) / (1 + d j)) = -(((1 - s : ℝ) : ℂ) * d j) := by
      push_cast; ring
    rw [this, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hfull : ∑ k : Fin m, ‖a - b * d k‖ ^ 2 =
      (m : ℝ) * ‖a‖ ^ 2 + ‖b‖ ^ 2 * ∑ k : Fin m, ‖d k‖ ^ 2 := by
    have hterm : ∀ k : Fin m,
        ‖a - b * d k‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 * ‖d k‖ ^ 2 - 2 * ((starRingEnd ℂ a * b) * d k).re := by
      intro k
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    have hre_zero : ∑ k : Fin m, ((starRingEnd ℂ a * b) * d k).re = 0 := by
      rw [← Complex.re_sum, ← Finset.mul_sum, hsum, mul_zero, Complex.zero_re]
    rw [hre_zero, mul_zero, sub_zero]
  have hsum_univ : ∑ k : Fin m, ‖(1 - (s : ℂ)) * (-d k) + (s : ℂ) * ((d j - d k) / (1 + d j))‖ ^ 2 =
      ((m : ℝ) * s ^ 2 * ‖d j‖ ^ 2 + ‖b‖ ^ 2 * ∑ k : Fin m, ‖d k‖ ^ 2) / ‖wj‖ ^ 2 := by
    have h1 : ∑ k : Fin m, ‖(1 - (s : ℂ)) * (-d k) + (s : ℂ) * ((d j - d k) / (1 + d j))‖ ^ 2 =
        (∑ k : Fin m, ‖a - b * d k‖ ^ 2) / ‖wj‖ ^ 2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro k _
      rw [hrewrite k, norm_div, div_pow]
    rw [h1, hfull]
    have ha_norm : ‖a‖ ^ 2 = s ^ 2 * ‖d j‖ ^ 2 := by
      dsimp only [a]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [ha_norm]; ring
  have herase := Finset.add_sum_erase Finset.univ
    (fun k : Fin m => ‖(1 - (s : ℂ)) * (-d k) + (s : ℂ) * ((d j - d k) / (1 + d j))‖ ^ 2) (Finset.mem_univ j)
  rw [hkj] at herase
  dsimp only [wj, b] at hsum_univ
  linarith

/-- Closed-form polynomial integral:
    `((m + 1 : ℕ) : ℝ) * ∫ s in (0:ℝ)..1, (1 - s) * ((1 - s) * A + s * B) ^ (m - 1) =
       (B ^ (m + 1) - A ^ (m + 1) - ((m + 1 : ℕ) : ℝ) * (B - A) * A ^ m) / ((m : ℝ) * (B - A) ^ 2)`. -/
theorem integral_one_sub_mul_linear_pow {m : ℕ} (hm : 1 ≤ m) {A B : ℝ} (hAB : A < B) :
    ((m + 1 : ℕ) : ℝ) * ∫ s in (0 : ℝ)..1, (1 - s) * ((1 - s) * A + s * B) ^ (m - 1) =
      (B ^ (m + 1) - A ^ (m + 1) - ((m + 1 : ℕ) : ℝ) * (B - A) * A ^ m) /
        ((m : ℝ) * (B - A) ^ 2) := by
  set D : ℝ := B - A
  have hD : D ≠ 0 := ne_of_gt (sub_pos.mpr hAB)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  let u : ℝ → ℝ := fun s => A + s * D
  let G : ℝ → ℝ := fun s =>
    (((m + 1 : ℕ) : ℝ) / D ^ 2) * ((B / (m : ℝ)) * (u s) ^ m - (1 / ((m + 1 : ℕ) : ℝ)) * (u s) ^ (m + 1))
  have hG_deriv : ∀ s : ℝ,
      HasDerivAt G (((m + 1 : ℕ) : ℝ) * (1 - s) * ((1 - s) * A + s * B) ^ (m - 1)) s := by
    intro s
    have hu : HasDerivAt u D s := by
      have h1 : HasDerivAt (fun x : ℝ => x * D) D s := by
        simpa using (hasDerivAt_id s).mul_const D
      convert (hasDerivAt_const s A).add h1 using 1
      ring
    have hpow1 : HasDerivAt (fun x : ℝ => (u x) ^ m) ((m : ℝ) * (u s) ^ (m - 1) * D) s :=
      hu.pow m
    have hpow2 : HasDerivAt (fun x : ℝ => (u x) ^ (m + 1))
        (((m + 1 : ℕ) : ℝ) * (u s) ^ m * D) s := by
      convert hu.pow (m + 1) using 1
      simp
    have hcomb := ((hpow1.const_mul (B / (m : ℝ))).sub (hpow2.const_mul (1 / ((m + 1 : ℕ) : ℝ)))).const_mul
      (((m + 1 : ℕ) : ℝ) / D ^ 2)
    convert hcomb using 1
    have hu_eq : u s = (1 - s) * A + s * B := by dsimp only [u, D]; ring
    have hpow_split : (u s) ^ m = (u s) ^ (m - 1) * u s := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
    rw [hpow_split, hu_eq]
    dsimp only [D]
    field_simp [hD, hm_ne, hm1_ne]
    ring
  have hcont : Continuous (fun s : ℝ => ((m + 1 : ℕ) : ℝ) * (1 - s) * ((1 - s) * A + s * B) ^ (m - 1)) := by
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hG_deriv s)
    (hcont.intervalIntegrable 0 1)
  have hlhs : ((m + 1 : ℕ) : ℝ) * ∫ s in (0 : ℝ)..1, (1 - s) * ((1 - s) * A + s * B) ^ (m - 1) =
      ∫ s in (0 : ℝ)..1, ((m + 1 : ℕ) : ℝ) * (1 - s) * ((1 - s) * A + s * B) ^ (m - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr; intro s _; ring
  rw [hlhs, hftc]
  have hu1 : u 1 = B := by dsimp only [u, D]; ring
  have hu0 : u 0 = A := by dsimp only [u, D]; ring
  dsimp only [G]
  rw [hu1, hu0]
  have hpowB : B * B ^ m = B ^ (m + 1) := by rw [pow_succ']
  dsimp only [D]
  field_simp [hD, hm_ne, hm1_ne]
  push_cast
  ring

/-- **AM-GM Product-to-Sum-of-Squares Bound** on a nonempty `Finset`:
    `(∏ i ∈ s, ‖z i‖) ^ 2 ≤ ((∑ i ∈ s, ‖z i‖ ^ 2) / s.card) ^ s.card`. -/
lemma prod_norm_sq_le_avg_sq_pow {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (z : ι → ℂ) :
    (∏ i ∈ s, ‖z i‖) ^ 2 ≤ ((∑ i ∈ s, ‖z i‖ ^ 2) / (s.card : ℝ)) ^ s.card := by
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hcard_ne : (s.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
  set w : ι → ℝ := fun _ => (1 : ℝ) / (s.card : ℝ)
  have hw_nn : ∀ i ∈ s, 0 ≤ w i := fun _ _ => by dsimp only [w]; positivity
  have hw_sum : ∑ i ∈ s, w i = 1 := by
    dsimp only [w]
    rw [Finset.sum_const, nsmul_eq_mul]
    field_simp [hcard_ne]
  have hamgm : ∏ i ∈ s, (‖z i‖ ^ 2) ^ (w i) ≤ ∑ i ∈ s, w i * (‖z i‖ ^ 2) :=
    Real.geom_mean_le_arith_mean_weighted s w (fun i => ‖z i‖ ^ 2) hw_nn hw_sum
      (fun i _ => sq_nonneg _)
  have hlhs_nn : 0 ≤ ∏ i ∈ s, (‖z i‖ ^ 2) ^ (w i) :=
    Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (sq_nonneg _) _)
  have hpow := pow_le_pow_left₀ hlhs_nn hamgm s.card
  have hlhs_eq : (∏ i ∈ s, (‖z i‖ ^ 2) ^ (w i)) ^ s.card = (∏ i ∈ s, ‖z i‖) ^ 2 := by
    rw [← Finset.prod_pow, ← Finset.prod_pow]
    apply Finset.prod_congr rfl; intro i _
    rw [← Real.rpow_natCast, ← Real.rpow_mul (sq_nonneg _)]
    dsimp only [w]
    have hmul : (1 : ℝ) / (s.card : ℝ) * (s.card : ℝ) = 1 := by field_simp [hcard_ne]
    rw [hmul, Real.rpow_one]
  have hrhs_eq : ∑ i ∈ s, w i * (‖z i‖ ^ 2) = (∑ i ∈ s, ‖z i‖ ^ 2) / (s.card : ℝ) := by
    dsimp only [w]
    rw [← Finset.mul_sum, one_div, div_eq_inv_mul]
  rw [hlhs_eq, hrhs_eq] at hpow
  exact hpow

/-- **Master Elementary Bound on the Residual `‖Δ_{n,j}(d)‖`**:
    For `n ≥ 3` (let `m = n - 1 ≥ 2`), centered `d` (`∑ k, d k = 0`), `0 < ρ < 1` with `∀ k, ‖d k‖ ≤ ρ`,
    and any `B0 > 1` whose square dominates the interpolation quadratic `f_m(s)` on `[0, 1]`,
    letting `A = ρ` and `B = ρ * B0`:
      `‖quotientResidual n d j‖ ≤ ‖d j‖ ^ 2 * ((B ^ n - A ^ n - n * (B - A) * A ^ (n - 1)) / ((n - 1) * (B - A) ^ 2))`. -/
theorem norm_quotientResidual_le {n : ℕ} (hn : 3 ≤ n) (d : Fin (n - 1) → ℂ)
    (hsum : ∑ k : Fin (n - 1), d k = 0) (j : Fin (n - 1))
    {ρ B0 : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1) (hB0 : 1 < B0)
    (hd : ∀ k, ‖d k‖ ≤ ρ)
    (hquad : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ((n - 1 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ) * (1 + s * (ρ / (1 - ρ))) ^ 2 +
        ((n - 1 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ) * s ^ 2 / (1 - ρ) ^ 2 -
        (1 : ℝ) / ((n - 2 : ℕ) : ℝ) * (1 - s) ^ 2 ≤
      ((1 - s) + s * B0) ^ 2) :
    ‖quotientResidual n d j‖ ≤
      ‖d j‖ ^ 2 *
        (((ρ * B0) ^ n - ρ ^ n - (n : ℝ) * (ρ * B0 - ρ) * ρ ^ (n - 1)) /
          (((n - 1 : ℕ) : ℝ) * (ρ * B0 - ρ) ^ 2)) := by
  let m : ℕ := n - 1
  have hm2 : 2 ≤ m := by omega
  have h1mρ_pos : 0 < 1 - ρ := by linarith
  have hwj_lb : 1 - ρ ≤ ‖1 + d j‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (-d j)
    rw [sub_neg_eq_add, norm_one, norm_neg] at h1
    linarith [hd j]
  have hwj_ne : 1 + d j ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hwj_lb; linarith
  rw [exact_factorization_integral (by omega) d j hwj_ne]
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
  set A : ℝ := ρ
  set B : ℝ := ρ * B0
  have hAB : A < B := by dsimp only [A, B]; nlinarith
  have hpointwise : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      ‖(1 - (s : ℂ)) * ∏ k ∈ Finset.univ.erase j,
          ((1 - (s : ℂ)) * (-d k) + (s : ℂ) * ((d j - d k) / (1 + d j)))‖ ≤
        (1 - s) * ((1 - s) * A + s * B) ^ (m - 1) := by
    intro s hs
    have hs0 : 0 ≤ s := le_of_lt hs.1
    have hs1 : s ≤ 1 := hs.2
    have h1s_nn : 0 ≤ 1 - s := by linarith
    rw [norm_mul, norm_prod]
    have h1s_norm : ‖(1 : ℂ) - (s : ℂ)‖ = 1 - s := by
      have : (1 : ℂ) - (s : ℂ) = ((1 - s : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1s_nn]
    rw [h1s_norm]
    apply mul_le_mul_of_nonneg_left _ h1s_nn
    -- Apply AM-GM on `Finset.univ.erase j` (cardinality `m - 1 ≥ 1`):
    have hcard_erase : (Finset.univ.erase j : Finset (Fin m)).card = m - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    have hne_erase : (Finset.univ.erase j : Finset (Fin m)).Nonempty := by
      rw [← Finset.card_pos, hcard_erase]; omega
    have hamgm := prod_norm_sq_le_avg_sq_pow (Finset.univ.erase j) hne_erase
      (fun k => (1 - (s : ℂ)) * (-d k) + (s : ℂ) * ((d j - d k) / (1 + d j)))
    rw [hcard_erase] at hamgm
    -- Bound the average squared norm using `sum_erase_interp_norm_sq` and `hquad`:
    have havg_le :
        (∑ k ∈ Finset.univ.erase j,
            ‖(1 - (s : ℂ)) * (-d k) + (s : ℂ) * ((d j - d k) / (1 + d j))‖ ^ 2) /
          ((m - 1 : ℕ) : ℝ) ≤
        ((1 - s) * A + s * B) ^ 2 := by
      rw [sum_erase_interp_norm_sq d hsum j hwj_ne s]
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
      have hwj_sq_pos : 0 < ‖1 + d j‖ ^ 2 := sq_pos_of_pos (lt_of_lt_of_le h1mρ_pos hwj_lb)
      -- Bound `‖1 + (1-s)*d_j‖ / ‖1 + d_j‖ = ‖1 - s*d_j/(1+d_j)‖ ≤ 1 + s * ρ / (1 - ρ)`:
      have hratio_le : ‖1 + ((1 - s : ℝ) : ℂ) * d j‖ / ‖1 + d j‖ ≤ 1 + s * (ρ / (1 - ρ)) := by
        have hid : (1 + ((1 - s : ℝ) : ℂ) * d j) / (1 + d j) = 1 - (s : ℂ) * (d j / (1 + d j)) := by
          push_cast; field_simp [hwj_ne]; ring
        rw [← norm_div, hid]
        calc ‖1 - (s : ℂ) * (d j / (1 + d j))‖
            ≤ ‖(1 : ℂ)‖ + ‖(s : ℂ) * (d j / (1 + d j))‖ := norm_sub_le _ _
          _ = 1 + s * (‖d j‖ / ‖1 + d j‖) := by
              rw [norm_one, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
          _ ≤ 1 + s * (ρ / (1 - ρ)) := by
              have hdiv : ‖d j‖ / ‖1 + d j‖ ≤ ρ / (1 - ρ) := by
                rw [div_le_div_iff₀ (lt_of_lt_of_le h1mρ_pos hwj_lb) h1mρ_pos]
                nlinarith [hd j, norm_nonneg (d j)]
              nlinarith
      have hratio_sq : ‖1 + ((1 - s : ℝ) : ℂ) * d j‖ ^ 2 / ‖1 + d j‖ ^ 2 ≤
          (1 + s * (ρ / (1 - ρ))) ^ 2 := by
        rw [← div_pow]
        exact pow_le_pow_left₀ (by positivity) hratio_le 2
      have hV_split : ∑ k : Fin m, ‖d k‖ ^ 2 ≤ ((m - 1 : ℕ) : ℝ) * ρ ^ 2 + ‖d j‖ ^ 2 := by
        rw [← Finset.add_sum_erase Finset.univ (fun k : Fin m => ‖d k‖ ^ 2) (Finset.mem_univ j)]
        have herase_le : ∑ k ∈ Finset.univ.erase j, ‖d k‖ ^ 2 ≤ ((m - 1 : ℕ) : ℝ) * ρ ^ 2 := by
          calc ∑ k ∈ Finset.univ.erase j, ‖d k‖ ^ 2
              ≤ ∑ _k ∈ Finset.univ.erase j, ρ ^ 2 :=
                Finset.sum_le_sum (fun k _ => pow_le_pow_left₀ (norm_nonneg _) (hd k) 2)
            _ = ((m - 1 : ℕ) : ℝ) * ρ ^ 2 := by rw [Finset.sum_const, hcard_erase, nsmul_eq_mul]
        linarith
      have hdj_sq_le : ‖d j‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hd j) 2
      have hinv_wj_sq : 1 / ‖1 + d j‖ ^ 2 ≤ 1 / (1 - ρ) ^ 2 := by
        rw [div_le_div_iff₀ hwj_sq_pos (sq_pos_of_pos h1mρ_pos)]
        nlinarith [pow_le_pow_left₀ (le_of_lt h1mρ_pos) hwj_lb 2]
      -- Step-by-step upper bound on the numerator:
      have hnum_le :
          ((m : ℝ) * s ^ 2 * ‖d j‖ ^ 2 +
            ‖1 + ((1 - s : ℝ) : ℂ) * d j‖ ^ 2 * (∑ k : Fin m, ‖d k‖ ^ 2)) / ‖1 + d j‖ ^ 2 -
            (1 - s) ^ 2 * ‖d j‖ ^ 2 ≤
          ((m : ℝ) * (1 + s * (ρ / (1 - ρ))) ^ 2 + (m : ℝ) * s ^ 2 / (1 - ρ) ^ 2 - (1 - s) ^ 2) * ρ ^ 2 := by
        have hstep1 :
            ((m : ℝ) * s ^ 2 * ‖d j‖ ^ 2 +
              ‖1 + ((1 - s : ℝ) : ℂ) * d j‖ ^ 2 * (∑ k : Fin m, ‖d k‖ ^ 2)) / ‖1 + d j‖ ^ 2 -
              (1 - s) ^ 2 * ‖d j‖ ^ 2 =
            (‖1 + ((1 - s : ℝ) : ℂ) * d j‖ ^ 2 / ‖1 + d j‖ ^ 2) * (∑ k : Fin m, ‖d k‖ ^ 2) +
            ((m : ℝ) * s ^ 2 / ‖1 + d j‖ ^ 2 - (1 - s) ^ 2) * ‖d j‖ ^ 2 := by
          field_simp [ne_of_gt hwj_sq_pos]; ring
        rw [hstep1]
        have hpart1 :
            (‖1 + ((1 - s : ℝ) : ℂ) * d j‖ ^ 2 / ‖1 + d j‖ ^ 2) * (∑ k : Fin m, ‖d k‖ ^ 2) ≤
            (1 + s * (ρ / (1 - ρ))) ^ 2 * (((m - 1 : ℕ) : ℝ) * ρ ^ 2 + ‖d j‖ ^ 2) := by
          have hnn1 : 0 ≤ ‖1 + ((1 - s : ℝ) : ℂ) * d j‖ ^ 2 / ‖1 + d j‖ ^ 2 := by positivity
          have hnn2 : 0 ≤ ∑ k : Fin m, ‖d k‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
          calc (‖1 + ((1 - s : ℝ) : ℂ) * d j‖ ^ 2 / ‖1 + d j‖ ^ 2) * (∑ k : Fin m, ‖d k‖ ^ 2)
              ≤ (1 + s * (ρ / (1 - ρ))) ^ 2 * (∑ k : Fin m, ‖d k‖ ^ 2) :=
                mul_le_mul_of_nonneg_right hratio_sq hnn2
            _ ≤ (1 + s * (ρ / (1 - ρ))) ^ 2 * (((m - 1 : ℕ) : ℝ) * ρ ^ 2 + ‖d j‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hV_split (sq_nonneg _)
        have hpart2 :
            ((m : ℝ) * s ^ 2 / ‖1 + d j‖ ^ 2 - (1 - s) ^ 2) * ‖d j‖ ^ 2 ≤
            ((m : ℝ) * s ^ 2 / (1 - ρ) ^ 2 - (1 - s) ^ 2) * ‖d j‖ ^ 2 := by
          have hms : (m : ℝ) * s ^ 2 / ‖1 + d j‖ ^ 2 ≤ (m : ℝ) * s ^ 2 / (1 - ρ) ^ 2 := by
            have hnn : 0 ≤ (m : ℝ) * s ^ 2 := by positivity
            calc (m : ℝ) * s ^ 2 / ‖1 + d j‖ ^ 2 = ((m : ℝ) * s ^ 2) * (1 / ‖1 + d j‖ ^ 2) := by ring
              _ ≤ ((m : ℝ) * s ^ 2) * (1 / (1 - ρ) ^ 2) := mul_le_mul_of_nonneg_left hinv_wj_sq hnn
              _ = (m : ℝ) * s ^ 2 / (1 - ρ) ^ 2 := by ring
          exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        have hcoeff_nn : 0 ≤ (1 + s * (ρ / (1 - ρ))) ^ 2 + (m : ℝ) * s ^ 2 / (1 - ρ) ^ 2 - (1 - s) ^ 2 := by
          have h1 : (1 - s) ^ 2 ≤ 1 := by nlinarith
          have h2 : 1 ≤ (1 + s * (ρ / (1 - ρ))) ^ 2 := by
            have : 0 ≤ s * (ρ / (1 - ρ)) := by positivity
            nlinarith
          have h3 : 0 ≤ (m : ℝ) * s ^ 2 / (1 - ρ) ^ 2 := by positivity
          linarith
        have hdj_step :
            ((1 + s * (ρ / (1 - ρ))) ^ 2 + (m : ℝ) * s ^ 2 / (1 - ρ) ^ 2 - (1 - s) ^ 2) * ‖d j‖ ^ 2 ≤
            ((1 + s * (ρ / (1 - ρ))) ^ 2 + (m : ℝ) * s ^ 2 / (1 - ρ) ^ 2 - (1 - s) ^ 2) * ρ ^ 2 :=
          mul_le_mul_of_nonneg_left hdj_sq_le hcoeff_nn
        have hm_cast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
          exact_mod_cast (show (m - 1) + 1 = m by omega)
        have hexp1 :
            (1 + s * (ρ / (1 - ρ))) ^ 2 * (((m - 1 : ℕ) : ℝ) * ρ ^ 2 + ‖d j‖ ^ 2) +
              ((m : ℝ) * s ^ 2 / (1 - ρ) ^ 2 - (1 - s) ^ 2) * ‖d j‖ ^ 2 =
            ((m - 1 : ℕ) : ℝ) * (1 + s * (ρ / (1 - ρ))) ^ 2 * ρ ^ 2 +
              ((1 + s * (ρ / (1 - ρ))) ^ 2 + (m : ℝ) * s ^ 2 / (1 - ρ) ^ 2 - (1 - s) ^ 2) * ‖d j‖ ^ 2 := by
          ring
        have hexp2 :
            ((m - 1 : ℕ) : ℝ) * (1 + s * (ρ / (1 - ρ))) ^ 2 * ρ ^ 2 +
              ((1 + s * (ρ / (1 - ρ))) ^ 2 + (m : ℝ) * s ^ 2 / (1 - ρ) ^ 2 - (1 - s) ^ 2) * ρ ^ 2 =
            ((m : ℝ) * (1 + s * (ρ / (1 - ρ))) ^ 2 + (m : ℝ) * s ^ 2 / (1 - ρ) ^ 2 - (1 - s) ^ 2) * ρ ^ 2 := by
          rw [← hm_cast]; ring
        linarith [hpart1, hpart2, hdj_step, hexp1, hexp2]
      have hq := hquad s ⟨hs0, hs1⟩
      have hm_eq : (n - 1 : ℕ) = m := rfl
      have hm2_eq : (n - 2 : ℕ) = m - 1 := by omega
      rw [hm_eq, hm2_eq] at hq
      have hdiv_eq :
          (((m : ℝ) * (1 + s * (ρ / (1 - ρ))) ^ 2 + (m : ℝ) * s ^ 2 / (1 - ρ) ^ 2 - (1 - s) ^ 2) * ρ ^ 2) /
            ((m - 1 : ℕ) : ℝ) =
          ((m : ℝ) / ((m - 1 : ℕ) : ℝ) * (1 + s * (ρ / (1 - ρ))) ^ 2 +
            (m : ℝ) / ((m - 1 : ℕ) : ℝ) * s ^ 2 / (1 - ρ) ^ 2 -
            (1 : ℝ) / ((m - 1 : ℕ) : ℝ) * (1 - s) ^ 2) * ρ ^ 2 := by
        field_simp [ne_of_gt hm1_pos]
      have hAB_eq : ((1 - s) + s * B0) ^ 2 * ρ ^ 2 = ((1 - s) * A + s * B) ^ 2 := by
        dsimp only [A, B]; ring
      calc (((m : ℝ) * s ^ 2 * ‖d j‖ ^ 2 +
              ‖1 + ((1 - s : ℝ) : ℂ) * d j‖ ^ 2 * (∑ k : Fin m, ‖d k‖ ^ 2)) / ‖1 + d j‖ ^ 2 -
              (1 - s) ^ 2 * ‖d j‖ ^ 2) / ((m - 1 : ℕ) : ℝ)
          ≤ (((m : ℝ) * (1 + s * (ρ / (1 - ρ))) ^ 2 + (m : ℝ) * s ^ 2 / (1 - ρ) ^ 2 - (1 - s) ^ 2) * ρ ^ 2) /
              ((m - 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hnum_le (le_of_lt hm1_pos)
        _ = ((m : ℝ) / ((m - 1 : ℕ) : ℝ) * (1 + s * (ρ / (1 - ρ))) ^ 2 +
              (m : ℝ) / ((m - 1 : ℕ) : ℝ) * s ^ 2 / (1 - ρ) ^ 2 -
              (1 : ℝ) / ((m - 1 : ℕ) : ℝ) * (1 - s) ^ 2) * ρ ^ 2 := hdiv_eq
        _ ≤ ((1 - s) + s * B0) ^ 2 * ρ ^ 2 := mul_le_mul_of_nonneg_right hq (sq_nonneg ρ)
        _ = ((1 - s) * A + s * B) ^ 2 := hAB_eq
    have hlin_nn : 0 ≤ (1 - s) * A + s * B := by dsimp only [A, B]; nlinarith
    have hsq_le : (∏ k ∈ Finset.univ.erase j,
          ‖(1 - (s : ℂ)) * (-d k) + (s : ℂ) * ((d j - d k) / (1 + d j))‖) ^ 2 ≤
        (((1 - s) * A + s * B) ^ (m - 1)) ^ 2 := by
      have hsum_nn : 0 ≤ (∑ k ∈ Finset.univ.erase j,
          ‖(1 - (s : ℂ)) * (-d k) + (s : ℂ) * ((d j - d k) / (1 + d j))‖ ^ 2) /
          ((m - 1 : ℕ) : ℝ) := by
        apply div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
      calc (∏ k ∈ Finset.univ.erase j,
              ‖(1 - (s : ℂ)) * (-d k) + (s : ℂ) * ((d j - d k) / (1 + d j))‖) ^ 2
          ≤ ((∑ k ∈ Finset.univ.erase j,
                ‖(1 - (s : ℂ)) * (-d k) + (s : ℂ) * ((d j - d k) / (1 + d j))‖ ^ 2) /
              ((m - 1 : ℕ) : ℝ)) ^ (m - 1) := hamgm
        _ ≤ (((1 - s) * A + s * B) ^ 2) ^ (m - 1) := pow_le_pow_left₀ hsum_nn havg_le (m - 1)
        _ = (((1 - s) * A + s * B) ^ (m - 1)) ^ 2 := by
            rw [← pow_mul, ← pow_mul, mul_comm 2 (m - 1)]
    have hprod_nn : 0 ≤ ∏ k ∈ Finset.univ.erase j,
        ‖(1 - (s : ℂ)) * (-d k) + (s : ℂ) * ((d j - d k) / (1 + d j))‖ :=
      Finset.prod_nonneg (fun _ _ => norm_nonneg _)
    set P_norm : ℝ := ∏ k ∈ Finset.univ.erase j,
      ‖(1 - (s : ℂ)) * (-d k) + (s : ℂ) * ((d j - d k) / (1 + d j))‖
    set Q_bound : ℝ := ((1 - s) * A + s * B) ^ (m - 1)
    have hQ_nn : 0 ≤ Q_bound := pow_nonneg hlin_nn (m - 1)
    nlinarith only [hsq_le, hprod_nn, hQ_nn]
  have hg_cont : Continuous (fun s : ℝ => (1 - s) * ((1 - s) * A + s * B) ^ (m - 1)) := by fun_prop
  have hint_le : ‖∫ s in (0 : ℝ)..1,
        ((1 - (s : ℂ)) * ∏ k ∈ Finset.univ.erase j,
          ((1 - (s : ℂ)) * (-d k) + (s : ℂ) * ((d j - d k) / (1 + d j))))‖ ≤
      ∫ s in (0 : ℝ)..1, (1 - s) * ((1 - s) * A + s * B) ^ (m - 1) :=
    intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
      (Filter.Eventually.of_forall hpointwise) (hg_cont.intervalIntegrable 0 1)
  have hclosed := integral_one_sub_mul_linear_pow (by omega : 1 ≤ m) hAB
  have hm1_eq : m + 1 = n := by omega
  rw [hm1_eq] at hclosed
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  calc (n : ℝ) * ‖d j‖ ^ 2 *
          ‖∫ s in (0 : ℝ)..1,
            ((1 - (s : ℂ)) * ∏ k ∈ Finset.univ.erase j,
              ((1 - (s : ℂ)) * (-d k) + (s : ℂ) * ((d j - d k) / (1 + d j))))‖
      ≤ (n : ℝ) * ‖d j‖ ^ 2 * ∫ s in (0 : ℝ)..1, (1 - s) * ((1 - s) * A + s * B) ^ (m - 1) :=
        mul_le_mul_of_nonneg_left hint_le (mul_nonneg hn_nn (sq_nonneg _))
    _ = ‖d j‖ ^ 2 * ((n : ℝ) * ∫ s in (0 : ℝ)..1, (1 - s) * ((1 - s) * A + s * B) ^ (m - 1)) := by ring
    _ = ‖d j‖ ^ 2 *
          ((B ^ n - A ^ n - (n : ℝ) * (B - A) * A ^ m) / ((m : ℝ) * (B - A) ^ 2)) := by
        rw [hclosed]

end DualSmale11
