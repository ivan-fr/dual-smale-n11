/-
  DualSmale11/Stage1Verified.lean

  Pure-kernel Lean 4.36.0 verification of ALL Stage-1 certificates (`stage1b.bin`, `stage1d_q0.bin`,
  `stage1d_q1.bin` — all 7 leaves and 4 angular splits) and exact reduction of `hQ0` and `hQ1`
  to the 2,048 two-variable Ordering B task roots (`tasks/tid_0000.bin .. tasks/tid_2047.bin`).

  Zero `sorry`, zero `admit`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.

  Highlights:
    1. Pure-integer (`ℤ × ℤ`) factored-homotopy + Fejér-Riesz unit-circle certificate engine
       checked directly inside Lean 4's kernel by `decide` (no `Rat`, no `gcd`, no Schur-Cohn
       coefficient blowup).
    2. `stage1b_closed`: unconditionally discharges the `hStage1b` hypothesis of
       `dual_smale_11_of_orderingB_polarCover` at `R1b = 734,003 / 2^20`.
    3. `stage1d_q0_closed` (4 `of_splitT` splits + 5 leaves) and `stage1d_q1_closed` (1 leaf):
       unconditionally discharge both Stage-1d upper-half annulus quadrants at `R1d = 681,574 / 2^20`.
    4. `stage1d_q0_of_tasks`, `stage1d_q1_of_tasks`, and the upgraded end-to-end top-level theorem
       `dual_smale_11_of_2048_tasks`, leaving ONLY the 2,048 exact two-variable task roots as hypotheses.
-/

import DualSmale11.ProofTree
import Mathlib.Tactic

open scoped BigOperators
open Polynomial Complex

namespace DualSmale11

/-! ### Part 1: Elementary Real/Complex Helpers & Pure-Integer Complex Arithmetic -/

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) :
    a ≤ b := by
  by_contra hlt
  push Not at hlt
  have hdiff : 0 < (a - b) * (a + b) := mul_pos (by linarith) (by linarith)
  linarith [show (a - b) * (a + b) = a ^ 2 - b ^ 2 by ring]

private lemma norm_le_abs_re_add_abs_im (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := by
  have h1 : ‖z‖ ^ 2 ≤ (|z.re| + |z.im|) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hnn : 0 ≤ |z.re| * |z.im| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have hsq1 : |z.re| ^ 2 = z.re ^ 2 := sq_abs z.re
    have hsq2 : |z.im| ^ 2 = z.im ^ 2 := sq_abs z.im
    have hre : z.re * z.re + z.im * z.im = z.re ^ 2 + z.im ^ 2 := by ring
    have hexp : (|z.re| + |z.im|) ^ 2 = |z.re| ^ 2 + 2 * (|z.re| * |z.im|) + |z.im| ^ 2 := by ring
    linarith
  exact le_of_sq_le_sq_nonneg (norm_nonneg z) (add_nonneg (abs_nonneg _) (abs_nonneg _)) h1

private lemma sq_add_le_young {a b γ : ℝ} (hγ : 0 < γ) :
    (a + b) ^ 2 ≤ (1 + γ) * a ^ 2 + (1 + 1 / γ) * b ^ 2 := by
  have hγ_ne : γ ≠ 0 := ne_of_gt hγ
  have hnn : 0 ≤ (γ * a - b) ^ 2 / γ := div_nonneg (sq_nonneg _) (le_of_lt hγ)
  have hid : (γ * a - b) ^ 2 / γ = (1 + γ) * a ^ 2 + (1 + 1 / γ) * b ^ 2 - (a + b) ^ 2 := by
    have hmul : γ * ((1 + γ) * a ^ 2 + (1 + 1 / γ) * b ^ 2 - (a + b) ^ 2) = (γ * a - b) ^ 2 := by
      have h1 : γ * (1 / γ) = 1 := mul_one_div_cancel hγ_ne
      calc γ * ((1 + γ) * a ^ 2 + (1 + 1 / γ) * b ^ 2 - (a + b) ^ 2)
          = γ * (1 + γ) * a ^ 2 + (γ + γ * (1 / γ)) * b ^ 2 - γ * (a + b) ^ 2 := by ring
        _ = γ * (1 + γ) * a ^ 2 + (γ + 1) * b ^ 2 - γ * (a + b) ^ 2 := by rw [h1]
        _ = (γ * a - b) ^ 2 := by ring
    exact (div_eq_iff hγ_ne).mpr (by linarith)
  linarith

private lemma fin_prod_ne_zero : ∀ {d : ℕ} (f : Fin d → ℂ), (∀ j, f j ≠ 0) → ∏ j : Fin d, f j ≠ 0
  | 0, _, _ => by simp
  | _ + 1, f, hf => by
      rw [Fin.prod_univ_castSucc]
      exact mul_ne_zero (fin_prod_ne_zero (fun j => f j.castSucc) (fun j => hf j.castSucc))
        (hf (Fin.last _))

private lemma prod_one_sub_ne_zero {d : ℕ} (c : ℂ) (hc : c ≠ 0) (μ : Fin d → ℂ)
    (hμ : ∀ j : Fin d, ‖μ j‖ < 1) :
    ∀ z : ℂ, ‖z‖ ≤ 1 → c * ∏ j : Fin d, (1 - μ j * z) ≠ 0 := by
  intro z hz
  apply mul_ne_zero hc
  apply fin_prod_ne_zero
  intro j
  have h1 := norm_sub_norm_le (1 : ℂ) (μ j * z)
  have hμz : ‖μ j * z‖ ≤ ‖μ j‖ := by
    rw [norm_mul]
    calc ‖μ j‖ * ‖z‖ ≤ ‖μ j‖ * 1 := mul_le_mul_of_nonneg_left hz (norm_nonneg _)
      _ = ‖μ j‖ := mul_one _
  rw [norm_one] at h1
  exact norm_pos_iff.mp (by linarith [hμ j])

/-- Pure-integer complex pair `(re, im) : ℤ × ℤ`. -/
abbrev ZC := ℤ × ℤ

def intAbs (x : ℤ) : ℤ := if x < 0 then -x else x

private lemma intAbs_cast (x : ℤ) : ((intAbs x : ℤ) : ℝ) = |(x : ℝ)| := by
  unfold intAbs
  split_ifs with hx
  · have hxr : (x : ℝ) < 0 := by exact_mod_cast hx
    rw [Int.cast_neg, abs_of_neg hxr]
  · have hxr : 0 ≤ (x : ℝ) := by exact_mod_cast (not_lt.mp hx)
    rw [abs_of_nonneg hxr]

def zcAdd (a b : ZC) : ZC := (a.1 + b.1, a.2 + b.2)
def zcSub (a b : ZC) : ZC := (a.1 - b.1, a.2 - b.2)
def zcMul (a b : ZC) : ZC := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)
def zcConj (a : ZC) : ZC := (a.1, -a.2)
def zcScale (s : ℤ) (a : ZC) : ZC := (s * a.1, s * a.2)
def zcNormSq (a : ZC) : ℤ := a.1 * a.1 + a.2 * a.2
def zcL1 (a : ZC) : ℤ := intAbs a.1 + intAbs a.2

/-- Universal boolean quantifier over `Fin n`, computable in Lean's kernel. -/
def allFin : ∀ {n : ℕ}, (Fin n → Bool) → Bool
  | 0, _ => true
  | _ + 1, f => allFin (fun i => f i.castSucc) && f (Fin.last _)

private lemma allFin_true : ∀ {n : ℕ} {f : Fin n → Bool},
    allFin f = true → ∀ i : Fin n, f i = true
  | 0, _, _, i => Fin.elim0 i
  | _ + 1, f, h, i => by
      simp only [allFin, Bool.and_eq_true] at h
      exact Fin.lastCases h.2 (fun j => allFin_true h.1 j) i

def zcSum : ∀ {n : ℕ}, (Fin n → ZC) → ZC
  | 0, _ => (0, 0)
  | _ + 1, f => zcAdd (zcSum (fun i => f i.castSucc)) (f (Fin.last _))

def intSum : ∀ {n : ℕ}, (Fin n → ℤ) → ℤ
  | 0, _ => 0
  | _ + 1, f => intSum (fun i => f i.castSucc) + f (Fin.last _)

private lemma intSum_cast : ∀ {n : ℕ} (f : Fin n → ℤ),
    ((intSum f : ℤ) : ℝ) = ∑ i : Fin n, (f i : ℝ)
  | 0, _ => by simp [intSum]
  | _ + 1, f => by
      simp only [intSum, Int.cast_add, Fin.sum_univ_castSucc, intSum_cast]

/-- Interpret `a : ZC` as `(a.1 / D) + i (a.2 / D) : ℂ`. -/
noncomputable def zcToC (D : ℤ) (a : ZC) : ℂ :=
  ⟨(a.1 : ℝ) / (D : ℝ), (a.2 : ℝ) / (D : ℝ)⟩

private lemma zcToC_zero (D : ℤ) : zcToC D (0, 0) = 0 := by
  apply Complex.ext <;> simp [zcToC]

private lemma zcToC_add (D : ℤ) (a b : ZC) :
    zcToC D (zcAdd a b) = zcToC D a + zcToC D b := by
  apply Complex.ext <;> simp only [zcToC, zcAdd, Complex.add_re, Complex.add_im, Int.cast_add] <;> ring

private lemma zcToC_sub (D : ℤ) (a b : ZC) :
    zcToC D (zcSub a b) = zcToC D a - zcToC D b := by
  apply Complex.ext <;> simp only [zcToC, zcSub, Complex.sub_re, Complex.sub_im, Int.cast_sub] <;> ring

private lemma zcToC_conj (D : ℤ) (a : ZC) :
    zcToC D (zcConj a) = starRingEnd ℂ (zcToC D a) := by
  apply Complex.ext <;>
    simp only [zcToC, zcConj, Complex.conj_re, Complex.conj_im, Int.cast_neg] <;> ring

private lemma zcToC_mul (D1 D2 : ℤ) (a b : ZC) :
    zcToC (D1 * D2) (zcMul a b) = zcToC D1 a * zcToC D2 b := by
  apply Complex.ext <;>
    simp only [zcToC, zcMul, Complex.mul_re, Complex.mul_im, Int.cast_sub, Int.cast_add,
      Int.cast_mul, div_mul_div_comm]
  · rw [sub_div]
  · rw [add_div]

private lemma zcToC_scale_cancel {S D : ℤ} (hD : (D : ℝ) ≠ 0) (a : ZC) :
    zcToC (S * D) (zcScale D a) = zcToC S a := by
  apply Complex.ext <;>
    simp only [zcToC, zcScale, Int.cast_mul]
  · rw [mul_comm (D : ℝ) (a.1 : ℝ), mul_div_mul_right _ _ hD]
  · rw [mul_comm (D : ℝ) (a.2 : ℝ), mul_div_mul_right _ _ hD]

private lemma zcToC_scale_div (D1 D2 : ℤ) (s : ℤ) (a : ZC) :
    zcToC (D1 * D2) (zcScale s a) = (((s : ℝ) / (D1 : ℝ)) : ℂ) * zcToC D2 a := by
  apply Complex.ext <;>
    simp only [zcToC, zcScale, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Int.cast_mul, zero_mul, sub_zero, add_zero, div_mul_div_comm]

private lemma zcToC_zcSum : ∀ {n : ℕ} (D : ℤ) (f : Fin n → ZC),
    zcToC D (zcSum f) = ∑ i : Fin n, zcToC D (f i)
  | 0, D, _ => by simp [zcSum, zcToC_zero]
  | _ + 1, D, f => by
      rw [zcSum, zcToC_add, zcToC_zcSum, Fin.sum_univ_castSucc]

private lemma norm_zcToC_le_l1 {D : ℤ} (hD : (0 : ℝ) < (D : ℝ)) (a : ZC) :
    ‖zcToC D a‖ ≤ (zcL1 a : ℝ) / (D : ℝ) := by
  have h1 := norm_le_abs_re_add_abs_im (zcToC D a)
  simp only [zcToC] at h1
  rw [abs_div, abs_div, abs_of_pos hD] at h1
  have h2 : (zcL1 a : ℝ) / (D : ℝ) = |(a.1 : ℝ)| / (D : ℝ) + |(a.2 : ℝ)| / (D : ℝ) := by
    simp only [zcL1, Int.cast_add, intAbs_cast]; ring
  linarith

private lemma norm_zcToC_lt_one {D : ℤ} (hD : (0 : ℝ) < (D : ℝ)) {a : ZC}
    (h : zcNormSq a < D * D) : ‖zcToC D a‖ < 1 := by
  have hlt_r : ((zcNormSq a : ℤ) : ℝ) < ((D * D : ℤ) : ℝ) := by exact_mod_cast h
  have hD2 : 0 < (D : ℝ) ^ 2 := pow_pos hD 2
  have hns : ‖zcToC D a‖ ^ 2 < 1 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [zcToC]
    have hlhs : (a.1 : ℝ) / (D : ℝ) * ((a.1 : ℝ) / (D : ℝ)) +
        (a.2 : ℝ) / (D : ℝ) * ((a.2 : ℝ) / (D : ℝ)) =
        ((zcNormSq a : ℤ) : ℝ) / (D : ℝ) ^ 2 := by
      simp only [zcNormSq, Int.cast_add, Int.cast_mul, div_mul_div_comm, ← add_div, ← sq]
    rw [hlhs, one_pow, div_lt_one hD2]
    simpa [Int.cast_mul, sq] using hlt_r
  by_contra hge
  push Not at hge
  have hdiff : 0 ≤ (‖zcToC D a‖ - 1) * (‖zcToC D a‖ + 1) :=
    mul_nonneg (by linarith) (by linarith [norm_nonneg (zcToC D a)])
  linarith [show (‖zcToC D a‖ - 1) * (‖zcToC D a‖ + 1) = ‖zcToC D a‖ ^ 2 - 1 ^ 2 by ring]

private lemma zcToC_ne_zero {D : ℤ} (hD : (D : ℝ) ≠ 0) {a : ZC} (ha : a ≠ (0, 0)) :
    zcToC D a ≠ 0 := by
  intro hz
  have hre : (a.1 : ℝ) / (D : ℝ) = 0 := by simpa [zcToC] using congrArg Complex.re hz
  have him : (a.2 : ℝ) / (D : ℝ) = 0 := by simpa [zcToC] using congrArg Complex.im hz
  have h1r : (a.1 : ℝ) = 0 := (div_eq_zero_iff.mp hre).resolve_right hD
  have h2r : (a.2 : ℝ) = 0 := (div_eq_zero_iff.mp him).resolve_right hD
  have h1 : a.1 = 0 := by exact_mod_cast h1r
  have h2 : a.2 = 0 := by exact_mod_cast h2r
  exact ha (Prod.ext h1 h2)

/-! ### Part 2: Exact Autocorrelation & Root-Product Expansion Soundness -/

/-- Exact complex autocorrelation `∑_{j, k ≤ j} p_j * conj(p_{j - k})`. -/
noncomputable def autoCorrC {d : ℕ} (p : Fin (d + 1) → ℂ) (k : ℕ) : ℂ :=
  ∑ j : Fin (d + 1), if h : k ≤ j.val then p j * starRingEnd ℂ (p ⟨j.val - k, by omega⟩) else 0

/-- Pure-integer autocorrelation matching `autoCorrC` at denominator `D * D`. -/
def zcAutoCorr {d : ℕ} (p : Fin (d + 1) → ZC) (k : ℕ) : ZC :=
  zcSum fun j : Fin (d + 1) =>
    if h : k ≤ j.val then zcMul (p j) (zcConj (p ⟨j.val - k, by omega⟩)) else (0, 0)

private lemma zcToC_zcAutoCorr {d : ℕ} (D : ℤ) (p : Fin (d + 1) → ZC) (k : ℕ) :
    zcToC (D * D) (zcAutoCorr p k) = autoCorrC (fun i => zcToC D (p i)) k := by
  unfold zcAutoCorr autoCorrC
  rw [zcToC_zcSum]
  apply Finset.sum_congr rfl; intro j _
  split_ifs with h
  · rw [zcToC_mul, zcToC_conj]
  · exact zcToC_zero (D * D)

private lemma norm_evalCoeffVec_sq_eq_autoCorr {d : ℕ} (p : Fin (d + 1) → ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖evalCoeffVec p z‖ ^ 2 =
      (autoCorrC p 0).re + 2 * ∑ k : Fin d, (autoCorrC p (k.val + 1) * z ^ (k.val + 1)).re := by
  have hz_mul : z * starRingEnd ℂ z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
  have hpow_ge : ∀ a b : ℕ, b ≤ a → z ^ a * (starRingEnd ℂ z) ^ b = z ^ (a - b) := by
    intro a b hba
    calc z ^ a * (starRingEnd ℂ z) ^ b
        = z ^ ((a - b) + b) * (starRingEnd ℂ z) ^ b := by rw [Nat.sub_add_cancel hba]
      _ = z ^ (a - b) * (z * starRingEnd ℂ z) ^ b := by rw [pow_add, mul_pow]; ring
      _ = z ^ (a - b) := by rw [hz_mul, one_pow, mul_one]
  let T : Fin (d + 1) → Fin (d + 1) → ℂ := fun j l =>
    (p j * starRingEnd ℂ (p l)) * (z ^ j.val * (starRingEnd ℂ z) ^ l.val)
  have hsq : ‖evalCoeffVec p z‖ ^ 2 = (∑ j : Fin (d + 1), ∑ l : Fin (d + 1), T j l).re := by
    have hmul : evalCoeffVec p z * starRingEnd ℂ (evalCoeffVec p z) =
        ∑ j : Fin (d + 1), ∑ l : Fin (d + 1), T j l := by
      unfold evalCoeffVec
      rw [map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro l _
      simp only [map_mul, map_pow, T]
      ring
    rw [← hmul, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hsq, Complex.re_sum]
  simp_rw [Complex.re_sum]
  have hsplit : ∀ j l : Fin (d + 1),
      (T j l).re =
        (if j = l then (T j l).re else 0) +
        (if l.val < j.val then (T j l).re else 0) +
        (if j.val < l.val then (T j l).re else 0) := by
    intro j l
    rcases lt_trichotomy l.val j.val with hlt | heq | hgt
    · have hne : j ≠ l := fun h => by subst h; omega
      have hng : ¬ j.val < l.val := by omega
      simp [hne, hlt, hng]
    · have hjeq : j = l := Fin.ext heq.symm
      have hn1 : ¬ l.val < j.val := by omega
      have hn2 : ¬ j.val < l.val := by omega
      simp [hjeq, hn1, hn2]
    · have hne : j ≠ l := fun h => by subst h; omega
      have hnl : ¬ l.val < j.val := by omega
      simp [hne, hnl, hgt]
  have hsum_split :
      (∑ j : Fin (d + 1), ∑ l : Fin (d + 1), (T j l).re) =
        (∑ j : Fin (d + 1), ∑ l : Fin (d + 1), if j = l then (T j l).re else 0) +
        (∑ j : Fin (d + 1), ∑ l : Fin (d + 1), if l.val < j.val then (T j l).re else 0) +
        (∑ j : Fin (d + 1), ∑ l : Fin (d + 1), if j.val < l.val then (T j l).re else 0) := by
    simp_rw [hsplit, Finset.sum_add_distrib]
  rw [hsum_split]
  have hdiag : (∑ j : Fin (d + 1), ∑ l : Fin (d + 1), if j = l then (T j l).re else 0) =
      (autoCorrC p 0).re := by
    unfold autoCorrC
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.sum_ite_eq Finset.univ j (fun l => (T j l).re)]
    simp only [Finset.mem_univ, ↓reduceIte, Nat.zero_le, ↓reduceDIte, Nat.sub_zero, T]
    rw [hpow_ge j.val j.val le_rfl, Nat.sub_self, pow_zero, mul_one]
  have hT_sym : ∀ j l : Fin (d + 1), (T l j).re = (T j l).re := by
    intro j l
    have hconj : T l j = starRingEnd ℂ (T j l) := by
      have hcc : ∀ x : ℂ, starRingEnd ℂ (starRingEnd ℂ x) = x := fun x => by
        apply Complex.ext <;> simp
      dsimp only [T]
      simp only [map_mul, map_pow, hcc]
      ring
    rw [hconj, Complex.conj_re]
  have hupper :
      (∑ j : Fin (d + 1), ∑ l : Fin (d + 1), if j.val < l.val then (T j l).re else 0) =
      (∑ j : Fin (d + 1), ∑ l : Fin (d + 1), if l.val < j.val then (T j l).re else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro l _
    apply Finset.sum_congr rfl; intro j _
    split_ifs <;> simp [hT_sym]
  have hlower :
      (∑ j : Fin (d + 1), ∑ l : Fin (d + 1), if l.val < j.val then (T j l).re else 0) =
      ∑ k : Fin d, (autoCorrC p (k.val + 1) * z ^ (k.val + 1)).re := by
    have hrhs : ∑ k : Fin d, (autoCorrC p (k.val + 1) * z ^ (k.val + 1)).re =
        ∑ j : Fin (d + 1), ∑ k : Fin d,
          if h : k.val + 1 ≤ j.val then
            (T j ⟨j.val - (k.val + 1), by omega⟩).re
          else 0 := by
      have hstep1 : ∀ k : Fin d,
          (autoCorrC p (k.val + 1) * z ^ (k.val + 1)).re =
          ∑ j : Fin (d + 1),
            if h : k.val + 1 ≤ j.val then (T j ⟨j.val - (k.val + 1), by omega⟩).re else 0 := by
        intro k
        unfold autoCorrC
        rw [Finset.sum_mul, Complex.re_sum]
        apply Finset.sum_congr rfl; intro j _
        by_cases hkj : k.val + 1 ≤ j.val
        · simp only [hkj, ↓reduceDIte, T]
          have hsub_le : j.val - (k.val + 1) ≤ j.val := Nat.sub_le _ _
          rw [hpow_ge j.val (j.val - (k.val + 1)) hsub_le]
          have hdiff : j.val - (j.val - (k.val + 1)) = k.val + 1 := by omega
          rw [hdiff]
        · simp only [hkj, ↓reduceDIte, zero_mul, Complex.zero_re]
      simp_rw [hstep1]
      exact Finset.sum_comm
    rw [hrhs]
    apply Finset.sum_congr rfl; intro j _
    rw [← Finset.sum_filter]
    have hfilt_rhs :
        (∑ k : Fin d, if h : k.val + 1 ≤ j.val then (T j ⟨j.val - (k.val + 1), by omega⟩).re else 0) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin d => k.val + 1 ≤ j.val),
          (T j ⟨j.val - (k.val + 1), by omega⟩).re := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro k _
      by_cases h : k.val + 1 ≤ j.val <;> simp [h]
    rw [hfilt_rhs]
    refine Finset.sum_bij
      (fun (l : Fin (d + 1)) (hl : l ∈ Finset.univ.filter (fun l : Fin (d + 1) => l.val < j.val)) =>
        (⟨j.val - l.val - 1, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl; omega⟩ : Fin d))
      ?_ ?_ ?_ ?_
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢; omega
    · intro l1 hl1 l2 hl2 heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl1 hl2
      have hval := congrArg Fin.val heq
      dsimp only at hval
      exact Fin.ext (by omega)
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine ⟨⟨j.val - (k.val + 1), by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · ext; dsimp only; omega
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      congr 1; ext; dsimp only; omega
  rw [hdiag, hupper, hlower]
  ring

/-- Multiply `p : Fin (k + 1) → ZC` by `(Dmu - μ * z)`. -/
def zcMulOneSub {k : ℕ} (Dmu : ℤ) (μ : ZC) (p : Fin (k + 1) → ZC) : Fin (k + 2) → ZC :=
  fun i =>
    let t1 : ZC := if h : i.val < k + 1 then zcScale Dmu (p ⟨i.val, h⟩) else (0, 0)
    let t2 : ZC := if h : 0 < i.val then zcMul μ (p ⟨i.val - 1, by omega⟩) else (0, 0)
    zcSub t1 t2

/-- Expand `a0 * ∏_{j < d} (Dmu - μ_j * z)` as an integer coefficient vector. -/
def zcExpandRootProd : ∀ {d : ℕ}, ℤ → ZC → (Fin d → ZC) → (Fin (d + 1) → ZC)
  | 0, _, a0, _ => fun _ => a0
  | _ + 1, Dmu, a0, μ =>
      zcMulOneSub Dmu (μ (Fin.last _)) (zcExpandRootProd Dmu a0 (fun j => μ j.castSucc))

private lemma evalCoeffVec_zcMulOneSub {k : ℕ} {S Dmu : ℤ} (hDmu : (Dmu : ℝ) ≠ 0)
    (μ : ZC) (p : Fin (k + 1) → ZC) (z : ℂ) :
    evalCoeffVec (fun i => zcToC (S * Dmu) (zcMulOneSub Dmu μ p i)) z =
      (1 - zcToC Dmu μ * z) * evalCoeffVec (fun i => zcToC S (p i)) z := by
  unfold evalCoeffVec zcMulOneSub
  have hsub : ∀ i : Fin (k + 2),
      zcToC (S * Dmu) (zcSub
        (if h : i.val < k + 1 then zcScale Dmu (p ⟨i.val, h⟩) else (0, 0))
        (if h : 0 < i.val then zcMul μ (p ⟨i.val - 1, by omega⟩) else (0, 0))) * z ^ i.val =
      zcToC (S * Dmu) (if h : i.val < k + 1 then zcScale Dmu (p ⟨i.val, h⟩) else (0, 0)) * z ^ i.val -
      zcToC (S * Dmu) (if h : 0 < i.val then zcMul μ (p ⟨i.val - 1, by omega⟩) else (0, 0)) * z ^ i.val := by
    intro i; rw [zcToC_sub, sub_mul]
  simp_rw [hsub]
  rw [Finset.sum_sub_distrib]
  have hsum1 :
      (∑ i : Fin (k + 2),
        zcToC (S * Dmu) (if h : i.val < k + 1 then zcScale Dmu (p ⟨i.val, h⟩) else (0, 0)) * z ^ i.val) =
      ∑ i : Fin (k + 1), zcToC S (p i) * z ^ i.val := by
    rw [Fin.sum_univ_castSucc]
    have hlast : ¬ (Fin.last (k + 1)).val < k + 1 := by simp
    simp only [hlast, ↓reduceDIte, zcToC_zero, zero_mul, add_zero]
    apply Finset.sum_congr rfl; intro i _
    have hi : i.castSucc.val < k + 1 := i.isLt
    simp only [hi, ↓reduceDIte, Fin.val_castSucc]
    rw [zcToC_scale_cancel hDmu]
  have hsum2 :
      (∑ i : Fin (k + 2),
        zcToC (S * Dmu) (if h : 0 < i.val then zcMul μ (p ⟨i.val - 1, by omega⟩) else (0, 0)) * z ^ i.val) =
      (zcToC Dmu μ * z) * ∑ i : Fin (k + 1), zcToC S (p i) * z ^ i.val := by
    rw [Fin.sum_univ_succ]
    have h0 : ¬ (0 < (0 : Fin (k + 2)).val) := by simp
    simp only [h0, ↓reduceDIte, zcToC_zero, zero_mul, zero_add]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    have hi : 0 < i.succ.val := by simp
    have hidx : (⟨i.succ.val - 1, by omega⟩ : Fin (k + 1)) = i := by ext; simp
    simp only [hi, ↓reduceDIte, hidx, Fin.val_succ]
    have hcomm : S * Dmu = Dmu * S := mul_comm S Dmu
    rw [hcomm, zcToC_mul, pow_succ]
    ring
  rw [hsum1, hsum2]
  ring

private lemma evalCoeffVec_zcExpandRootProd : ∀ {d : ℕ} {D Dmu : ℤ} (_hDmu : (Dmu : ℝ) ≠ 0)
    (a0 : ZC) (μ : Fin d → ZC) (z : ℂ),
    evalCoeffVec (fun i => zcToC (D * Dmu ^ d) (zcExpandRootProd Dmu a0 μ i)) z =
      zcToC D a0 * ∏ j : Fin d, (1 - zcToC Dmu (μ j) * z)
  | 0, D, _, _, a0, _, z => by
      simp [evalCoeffVec, zcExpandRootProd]
  | k + 1, D, Dmu, hDmu, a0, μ, z => by
      have hpow : D * Dmu ^ (k + 1) = (D * Dmu ^ k) * Dmu := by ring
      rw [hpow, zcExpandRootProd, evalCoeffVec_zcMulOneSub hDmu,
        evalCoeffVec_zcExpandRootProd hDmu, Fin.prod_univ_castSucc]
      ring

/-! ### Part 3: Pure-Integer Certificate Checker & Master Soundness Theorems -/

/-- Exact integer `L1` discrepancy between `p * Dmu^d` and `zcExpandRootProd Dmu (p 0) μ`. -/
def zcDeltaG {d : ℕ} (Dmu : ℤ) (p : Fin (d + 1) → ZC) (μ : Fin d → ZC) : ℤ :=
  let g := zcExpandRootProd Dmu (p 0) μ
  intSum fun r : Fin (d + 1) => zcL1 (zcSub (zcScale (Dmu ^ d) (p r)) (g r))

/-- Exact integer Hermitian residual Laurent coefficient at lag `k`:
    `C2D * ac(p)[k] - c2Num * ac(p1)[k] - C2D * ac(s)[k] - (if k = 0 then c1Scaled else 0)`. -/
def zcResCoeff {d : ℕ} (C2D c1Scaled c2Num : ℤ)
    (p p1 s : Fin (d + 1) → ZC) (k : ℕ) : ZC :=
  let hp := zcScale C2D (zcAutoCorr p k)
  let hp1 := zcScale c2Num (zcAutoCorr p1 k)
  let hs := zcScale C2D (zcAutoCorr s k)
  let base := zcSub (zcSub hp hp1) hs
  if k = 0 then (base.1 - c1Scaled, base.2) else base

/-- Single pure-integer certificate verifier checked inside Lean 4's kernel by `decide`. -/
def checkIntCert (d : ℕ) (D Dmu C2D : ℤ)
    (p p1 s : Fin (d + 1) → ZC) (μ : Fin d → ZC) (c1Scaled c2Num : ℤ) : Bool :=
  decide (p 0 ≠ (0, 0)) &&
  allFin (fun j : Fin d => decide (zcNormSq (μ j) < Dmu * Dmu)) &&
  decide (2 * zcDeltaG Dmu p μ < D * Dmu ^ d) &&
  decide (0 ≤ (zcResCoeff C2D c1Scaled c2Num p p1 s 0).1 -
    2 * intSum (fun k : Fin d => zcL1 (zcResCoeff C2D c1Scaled c2Num p p1 s (k.val + 1))))

/-- Pure-integer rounding-error checker verifying `|numRe/Q - p.1/D| ≤ 1/(2D)` and
    `|numIm/Q - p.2/D| ≤ 1/(2D)` for all `r : Fin (d + 1)`. -/
def checkErrInt (d : ℕ) (D Q : ℤ) (numRe numIm : Fin (d + 1) → ℤ)
    (p : Fin (d + 1) → ZC) : Bool :=
  allFin fun r : Fin (d + 1) =>
    decide (2 * intAbs (D * numRe r - (p r).1 * Q) ≤ Q) &&
    decide (2 * intAbs (D * numIm r - (p r).2 * Q) ≤ Q)

private lemma err_of_checkErrInt {d : ℕ} {D Q : ℤ}
    (hD : (0 : ℝ) < (D : ℝ)) (hQ : (0 : ℝ) < (Q : ℝ))
    {numRe numIm : Fin (d + 1) → ℤ} {p : Fin (d + 1) → ZC}
    (hchk : checkErrInt d D Q numRe numIm p = true)
    (f : Fin (d + 1) → ℂ)
    (hf : ∀ r : Fin (d + 1), f r = ⟨(numRe r : ℝ) / (Q : ℝ), (numIm r : ℝ) / (Q : ℝ)⟩) :
    ∀ z : ℂ, ‖z‖ = 1 →
      ‖evalCoeffVec f z - evalCoeffVec (fun r => zcToC D (p r)) z‖ ≤ ((d + 1 : ℕ) : ℝ) / (D : ℝ) := by
  have hall := allFin_true hchk
  have hbound : ∀ (n k : ℤ), 2 * intAbs (D * n - k * Q) ≤ Q →
      |(n : ℝ) / (Q : ℝ) - (k : ℝ) / (D : ℝ)| ≤ 1 / (2 * (D : ℝ)) := by
    intro n k hle
    have hD_ne : (D : ℝ) ≠ 0 := ne_of_gt hD
    have hQ_ne : (Q : ℝ) ≠ 0 := ne_of_gt hQ
    have hle_r : (2 : ℝ) * |(D : ℝ) * (n : ℝ) - (k : ℝ) * (Q : ℝ)| ≤ (Q : ℝ) := by
      have hcast : ((2 * intAbs (D * n - k * Q) : ℤ) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hle
      simpa only [Int.cast_mul, Int.cast_ofNat, intAbs_cast, Int.cast_sub] using hcast
    have hmul_eq : (D : ℝ) * (Q : ℝ) * ((n : ℝ) / (Q : ℝ) - (k : ℝ) / (D : ℝ)) =
        (D : ℝ) * (n : ℝ) - (k : ℝ) * (Q : ℝ) := by
      calc (D : ℝ) * (Q : ℝ) * ((n : ℝ) / (Q : ℝ) - (k : ℝ) / (D : ℝ))
          = (D : ℝ) * ((Q : ℝ) * ((n : ℝ) / (Q : ℝ))) - (Q : ℝ) * ((D : ℝ) * ((k : ℝ) / (D : ℝ))) := by ring
        _ = (D : ℝ) * (n : ℝ) - (Q : ℝ) * (k : ℝ) := by rw [mul_div_cancel₀ _ hQ_ne, mul_div_cancel₀ _ hD_ne]
        _ = (D : ℝ) * (n : ℝ) - (k : ℝ) * (Q : ℝ) := by ring
    have habs_eq : (D : ℝ) * (Q : ℝ) * |(n : ℝ) / (Q : ℝ) - (k : ℝ) / (D : ℝ)| =
        |(D : ℝ) * (n : ℝ) - (k : ℝ) * (Q : ℝ)| := by
      rw [← hmul_eq, abs_mul, abs_of_pos (mul_pos hD hQ)]
    rw [← habs_eq] at hle_r
    have h2D : 2 * (D : ℝ) * |(n : ℝ) / (Q : ℝ) - (k : ℝ) / (D : ℝ)| ≤ 1 := by
      have hmulQ : (2 * (D : ℝ) * |(n : ℝ) / (Q : ℝ) - (k : ℝ) / (D : ℝ)|) * (Q : ℝ) ≤ 1 * (Q : ℝ) := by
        linarith
      exact le_of_mul_le_mul_right hmulQ hQ
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (D : ℝ))]
    linarith
  intro z hz
  unfold evalCoeffVec
  rw [← Finset.sum_sub_distrib]
  calc ‖∑ r : Fin (d + 1), (f r * z ^ r.val - zcToC D (p r) * z ^ r.val)‖
      ≤ ∑ r : Fin (d + 1), ‖f r * z ^ r.val - zcToC D (p r) * z ^ r.val‖ := norm_sum_le _ _
    _ ≤ ∑ _r : Fin (d + 1), (1 / (D : ℝ)) := by
        apply Finset.sum_le_sum; intro r _
        have hr := hall r
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
        have hre := hbound (numRe r) (p r).1 hr.1
        have him := hbound (numIm r) (p r).2 hr.2
        have hsub : f r * z ^ r.val - zcToC D (p r) * z ^ r.val = (f r - zcToC D (p r)) * z ^ r.val := by ring
        rw [hsub, norm_mul, norm_pow, hz, one_pow, mul_one]
        have hle := norm_le_abs_re_add_abs_im (f r - zcToC D (p r))
        have hfr_re : (f r - zcToC D (p r)).re = (numRe r : ℝ) / (Q : ℝ) - ((p r).1 : ℝ) / (D : ℝ) := by
          simp [hf r, zcToC]
        have hfr_im : (f r - zcToC D (p r)).im = (numIm r : ℝ) / (Q : ℝ) - ((p r).2 : ℝ) / (D : ℝ) := by
          simp [hf r, zcToC]
        rw [hfr_re, hfr_im] at hle
        have hhalf : 1 / (2 * (D : ℝ)) + 1 / (2 * (D : ℝ)) = 1 / (D : ℝ) := by
          rw [← add_div, show (1 : ℝ) + 1 = 2 * 1 by norm_num,
            mul_div_mul_left 1 (D : ℝ) (by norm_num : (2 : ℝ) ≠ 0)]
        linarith
    _ = ((d + 1 : ℕ) : ℝ) / (D : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Core circle positivity + zero-freeness extractor from `checkIntCert = true`. -/
private lemma circle_bound_and_zero_free_of_checkIntCert {d : ℕ} {D Dmu C2D c1Scaled c2Num : ℤ}
    (hD : (0 : ℝ) < (D : ℝ)) (hDmu : (0 : ℝ) < (Dmu : ℝ)) (hC2D : (0 : ℝ) < (C2D : ℝ))
    {p p1 s : Fin (d + 1) → ZC} {μ : Fin d → ZC}
    (hchk : checkIntCert d D Dmu C2D p p1 s μ c1Scaled c2Num = true) :
    (∀ z : ℂ, ‖z‖ = 1 →
      (c1Scaled : ℝ) / ((C2D : ℝ) * (D : ℝ) ^ 2) +
        ((c2Num : ℝ) / (C2D : ℝ)) * ‖evalCoeffVec (fun r => zcToC D (p1 r)) z‖ ^ 2 ≤
        ‖evalCoeffVec (fun r => zcToC D (p r)) z‖ ^ 2) ∧
    (∀ z : ℂ, ‖z‖ = 1 →
      ‖evalCoeffVec (fun r => zcToC D (p r)) z -
        zcToC D (p 0) * ∏ j : Fin d, (1 - zcToC Dmu (μ j) * z)‖ ≤ 1 / 2) ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 →
      zcToC D (p 0) * ∏ j : Fin d, (1 - zcToC Dmu (μ j) * z) ≠ 0) := by
  simp only [checkIntCert, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨hp0, hmus⟩, hdel⟩, hres⟩
  have hD_ne : (D : ℝ) ≠ 0 := ne_of_gt hD
  have hDmu_ne : (Dmu : ℝ) ≠ 0 := ne_of_gt hDmu
  have hC2D_ne : (C2D : ℝ) ≠ 0 := ne_of_gt hC2D
  set scale : ℤ := C2D * (D * D)
  have hscale_pos : (0 : ℝ) < (scale : ℝ) := by
    simp only [scale, Int.cast_mul]; positivity
  refine ⟨?_, ?_, ?_⟩
  · -- Part A: Circle quadratic inequality from autocorrelation + diagonal dominance
    intro z hz
    have hE_eq : ∀ k : ℕ,
        zcToC scale (zcResCoeff C2D c1Scaled c2Num p p1 s k) =
          autoCorrC (fun r => zcToC D (p r)) k -
          (((c2Num : ℝ) / (C2D : ℝ)) : ℂ) * autoCorrC (fun r => zcToC D (p1 r)) k -
          autoCorrC (fun r => zcToC D (s r)) k -
          (if k = 0 then (((c1Scaled : ℝ) / ((C2D : ℝ) * (D : ℝ) ^ 2)) : ℂ) else 0) := by
      intro k
      unfold zcResCoeff
      have hscale_eq : scale = C2D * (D * D) := rfl
      have h1 : zcToC scale (zcScale C2D (zcAutoCorr p k)) =
          autoCorrC (fun r => zcToC D (p r)) k := by
        rw [hscale_eq, mul_comm C2D (D * D), zcToC_scale_cancel hC2D_ne, zcToC_zcAutoCorr]
      have h2 : zcToC scale (zcScale c2Num (zcAutoCorr p1 k)) =
          (((c2Num : ℝ) / (C2D : ℝ)) : ℂ) * autoCorrC (fun r => zcToC D (p1 r)) k := by
        rw [hscale_eq, zcToC_scale_div, zcToC_zcAutoCorr]
      have h3 : zcToC scale (zcScale C2D (zcAutoCorr s k)) =
          autoCorrC (fun r => zcToC D (s r)) k := by
        rw [hscale_eq, mul_comm C2D (D * D), zcToC_scale_cancel hC2D_ne, zcToC_zcAutoCorr]
      split_ifs with hk0
      · have hpair : ∀ (b : ZC),
            zcToC scale (b.1 - c1Scaled, b.2) =
              zcToC scale b - (((c1Scaled : ℝ) / ((C2D : ℝ) * (D : ℝ) ^ 2)) : ℂ) := by
          intro b
          apply Complex.ext
          · simp only [zcToC, scale, Complex.sub_re, Complex.ofReal_re, Int.cast_sub, Int.cast_mul,
              ← sq, sub_div]
          · simp only [zcToC, Complex.sub_im, Complex.ofReal_im, sub_zero]
        rw [hpair, zcToC_sub, zcToC_sub, h1, h2, h3]
      · rw [zcToC_sub, zcToC_sub, h1, h2, h3, sub_zero]
    have hdiff_id :
        ‖evalCoeffVec (fun r => zcToC D (p r)) z‖ ^ 2 -
          ((c2Num : ℝ) / (C2D : ℝ)) * ‖evalCoeffVec (fun r => zcToC D (p1 r)) z‖ ^ 2 -
          ‖evalCoeffVec (fun r => zcToC D (s r)) z‖ ^ 2 -
          (c1Scaled : ℝ) / ((C2D : ℝ) * (D : ℝ) ^ 2) =
        (zcToC scale (zcResCoeff C2D c1Scaled c2Num p p1 s 0)).re +
          2 * ∑ k : Fin d, (zcToC scale (zcResCoeff C2D c1Scaled c2Num p p1 s (k.val + 1)) * z ^ (k.val + 1)).re := by
      rw [norm_evalCoeffVec_sq_eq_autoCorr _ hz,
        norm_evalCoeffVec_sq_eq_autoCorr _ hz,
        norm_evalCoeffVec_sq_eq_autoCorr _ hz]
      have h0 := congrArg Complex.re (hE_eq 0)
      simp only [↓reduceIte, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero] at h0
      have hk : ∀ k : Fin d,
          (zcToC scale (zcResCoeff C2D c1Scaled c2Num p p1 s (k.val + 1)) * z ^ (k.val + 1)).re =
            (autoCorrC (fun r => zcToC D (p r)) (k.val + 1) * z ^ (k.val + 1)).re -
            ((c2Num : ℝ) / (C2D : ℝ)) * (autoCorrC (fun r => zcToC D (p1 r)) (k.val + 1) * z ^ (k.val + 1)).re -
            (autoCorrC (fun r => zcToC D (s r)) (k.val + 1) * z ^ (k.val + 1)).re := by
        intro k
        have heq := hE_eq (k.val + 1)
        have hne : k.val + 1 ≠ 0 := by omega
        simp only [hne, ↓reduceIte, sub_zero] at heq
        rw [heq, sub_mul, sub_mul, mul_assoc]
        simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
      simp_rw [hk, Finset.sum_sub_distrib, ← Finset.mul_sum]
      linarith
    have htail_ge :
        -(∑ k : Fin d, (zcL1 (zcResCoeff C2D c1Scaled c2Num p p1 s (k.val + 1)) : ℝ) / (scale : ℝ)) ≤
          ∑ k : Fin d, (zcToC scale (zcResCoeff C2D c1Scaled c2Num p p1 s (k.val + 1)) * z ^ (k.val + 1)).re := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum; intro k _
      have hre := (abs_le.mp (Complex.abs_re_le_norm
        (zcToC scale (zcResCoeff C2D c1Scaled c2Num p p1 s (k.val + 1)) * z ^ (k.val + 1)))).1
      rw [norm_mul, norm_pow, hz, one_pow, mul_one] at hre
      have hl1 := norm_zcToC_le_l1 hscale_pos (zcResCoeff C2D c1Scaled c2Num p p1 s (k.val + 1))
      linarith
    have hdom_r :
        0 ≤ ((zcResCoeff C2D c1Scaled c2Num p p1 s 0).1 : ℝ) / (scale : ℝ) -
          2 * ∑ k : Fin d, (zcL1 (zcResCoeff C2D c1Scaled c2Num p p1 s (k.val + 1)) : ℝ) / (scale : ℝ) := by
      have hres_r : (0 : ℝ) ≤
          ((zcResCoeff C2D c1Scaled c2Num p p1 s 0).1 : ℝ) -
            2 * ∑ k : Fin d, (zcL1 (zcResCoeff C2D c1Scaled c2Num p p1 s (k.val + 1)) : ℝ) := by
        have hc : (0 : ℝ) ≤ (((zcResCoeff C2D c1Scaled c2Num p p1 s 0).1 -
            2 * intSum (fun k : Fin d => zcL1 (zcResCoeff C2D c1Scaled c2Num p p1 s (k.val + 1))) : ℤ) : ℝ) := by
          exact_mod_cast hres
        simpa only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, intSum_cast] using hc
      have hdiv := div_nonneg hres_r (le_of_lt hscale_pos)
      have hrew : (((zcResCoeff C2D c1Scaled c2Num p p1 s 0).1 : ℝ) -
          2 * ∑ k : Fin d, (zcL1 (zcResCoeff C2D c1Scaled c2Num p p1 s (k.val + 1)) : ℝ)) / (scale : ℝ) =
          ((zcResCoeff C2D c1Scaled c2Num p p1 s 0).1 : ℝ) / (scale : ℝ) -
            2 * ∑ k : Fin d, (zcL1 (zcResCoeff C2D c1Scaled c2Num p p1 s (k.val + 1)) : ℝ) / (scale : ℝ) := by
        rw [sub_div, mul_div_assoc, Finset.sum_div]
      linarith
    have hre0 : (zcToC scale (zcResCoeff C2D c1Scaled c2Num p p1 s 0)).re =
        ((zcResCoeff C2D c1Scaled c2Num p p1 s 0).1 : ℝ) / (scale : ℝ) := rfl
    have hs_nn : 0 ≤ ‖evalCoeffVec (fun r => zcToC D (s r)) z‖ ^ 2 := sq_nonneg _
    linarith
  · -- Part B: Circle distance `‖p_app(z) - g(z)‖ ≤ 1 / 2`
    intro z hz
    rw [← evalCoeffVec_zcExpandRootProd hDmu_ne (p 0) μ z]
    have hDpow_pos : (0 : ℝ) < ((D * Dmu ^ d : ℤ) : ℝ) := by
      simp only [Int.cast_mul, Int.cast_pow]; positivity
    have hDmu_pow_ne : ((Dmu ^ d : ℤ) : ℝ) ≠ 0 := by
      simp only [Int.cast_pow]; exact pow_ne_zero d hDmu_ne
    unfold evalCoeffVec
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ r : Fin (d + 1),
          (zcToC D (p r) * z ^ r.val - zcToC (D * Dmu ^ d) (zcExpandRootProd Dmu (p 0) μ r) * z ^ r.val)‖
        ≤ ∑ r : Fin (d + 1),
          ‖zcToC D (p r) * z ^ r.val - zcToC (D * Dmu ^ d) (zcExpandRootProd Dmu (p 0) μ r) * z ^ r.val‖ :=
            norm_sum_le _ _
      _ ≤ ∑ r : Fin (d + 1),
          (zcL1 (zcSub (zcScale (Dmu ^ d) (p r)) (zcExpandRootProd Dmu (p 0) μ r)) : ℝ) /
            ((D * Dmu ^ d : ℤ) : ℝ) := by
          apply Finset.sum_le_sum; intro r _
          have hsub : zcToC D (p r) * z ^ r.val -
              zcToC (D * Dmu ^ d) (zcExpandRootProd Dmu (p 0) μ r) * z ^ r.val =
              zcToC (D * Dmu ^ d) (zcSub (zcScale (Dmu ^ d) (p r)) (zcExpandRootProd Dmu (p 0) μ r)) * z ^ r.val := by
            rw [zcToC_sub, zcToC_scale_cancel hDmu_pow_ne]; ring
          rw [hsub, norm_mul, norm_pow, hz, one_pow, mul_one]
          exact norm_zcToC_le_l1 hDpow_pos _
      _ = ((zcDeltaG Dmu p μ : ℤ) : ℝ) / ((D * Dmu ^ d : ℤ) : ℝ) := by
          unfold zcDeltaG
          rw [← Finset.sum_div, intSum_cast]
      _ ≤ 1 / 2 := by
          have hdel_r : (2 : ℝ) * ((zcDeltaG Dmu p μ : ℤ) : ℝ) < ((D * Dmu ^ d : ℤ) : ℝ) := by
            have hc : ((2 * zcDeltaG Dmu p μ : ℤ) : ℝ) < ((D * Dmu ^ d : ℤ) : ℝ) := by
              exact_mod_cast hdel
            simpa only [Int.cast_mul, Int.cast_ofNat] using hc
          rw [div_le_iff₀ hDpow_pos]
          linarith
  · -- Part C: Zero-freeness of `g(z)` on `‖z‖ ≤ 1`
    apply prod_one_sub_ne_zero (zcToC D (p 0)) (zcToC_ne_zero hD_ne hp0)
    intro j
    have hj := allFin_true hmus j
    simp only [decide_eq_true_eq] at hj
    exact norm_zcToC_lt_one hDmu hj

/-- **MASTER CONSTANT-POLYNOMIAL CERTIFICATION THEOREM** (used for Stage 1b):
    Pure-kernel homotopy + Fejér-Riesz closure for `rad = 0`. -/
private theorem cert_disk_gt_one_const {d : ℕ} {D Dmu Q c1Scaled : ℤ} {m : ℝ}
    (hD : (0 : ℝ) < (D : ℝ)) (hDmu : (0 : ℝ) < (Dmu : ℝ)) (hQ : (0 : ℝ) < (Q : ℝ))
    (hm : 1 < m) (hmargin : 1 + ((d + 1 : ℕ) : ℝ) / (D : ℝ) < m)
    (hc1 : m ^ 2 ≤ (c1Scaled : ℝ) / ((1 : ℝ) * (D : ℝ) ^ 2))
    (numRe numIm : Fin (d + 1) → ℤ)
    (p s : Fin (d + 1) → ZC) (μ : Fin d → ZC)
    (hchk : checkIntCert d D Dmu 1 p (fun _ => (0, 0)) s μ c1Scaled 0 = true)
    (herr : checkErrInt d D Q numRe numIm p = true)
    (f : Fin (d + 1) → ℂ)
    (hf : ∀ r : Fin (d + 1), f r = ⟨(numRe r : ℝ) / (Q : ℝ), (numIm r : ℝ) / (Q : ℝ)⟩) :
    ∀ z : ℂ, ‖z‖ ≤ 1 → 1 < ‖evalCoeffVec f z‖ := by
  rcases circle_bound_and_zero_free_of_checkIntCert hD hDmu (by norm_num : (0 : ℝ) < ((1 : ℤ) : ℝ)) hchk
    with ⟨hcircle, hdist_g, hg_nz⟩
  set pApp : Fin (d + 1) → ℂ := fun r => zcToC D (p r)
  set g : ℂ → ℂ := fun z => zcToC D (p 0) * ∏ j : Fin d, (1 - zcToC Dmu (μ j) * z)
  have hp_bdy : ∀ z : ℂ, ‖z‖ = 1 → m ≤ ‖evalCoeffVec pApp z‖ := by
    intro z hz
    have hc := hcircle z hz
    simp only [Int.cast_one, Int.cast_zero, zero_div, zero_mul, add_zero] at hc
    exact le_of_sq_le_sq_nonneg (by linarith) (norm_nonneg _) (le_trans hc1 hc)
  have hp_nz : ∀ z : ℂ, ‖z‖ ≤ 1 → evalCoeffVec pApp z ≠ 0 := by
    have hg_eq : g = evalCoeffVec (fun i => zcToC (D * Dmu ^ d) (zcExpandRootProd Dmu (p 0) μ i)) := by
      funext z; exact (evalCoeffVec_zcExpandRootProd (ne_of_gt hDmu) (p 0) μ z).symm
    let F0 : ℝ → ℂ → ℂ := fun t z => g z + (t : ℂ) * (evalCoeffVec pApp z - g z)
    have hcont : Continuous (Function.uncurry F0) := by
      dsimp only [Function.uncurry, F0]
      have hc1' : Continuous (fun q : ℝ × ℂ => g q.2) := by
        rw [hg_eq]; exact (continuous_evalCoeffVec _).comp continuous_snd
      have hc2' : Continuous (fun q : ℝ × ℂ => evalCoeffVec pApp q.2) :=
        (continuous_evalCoeffVec pApp).comp continuous_snd
      have hct : Continuous (fun q : ℝ × ℂ => (q.1 : ℂ)) :=
        Complex.continuous_ofReal.comp continuous_fst
      exact hc1'.add (hct.mul (hc2'.sub hc1'))
    have hdiff : ∀ t ∈ Set.Icc (0 : ℝ) 1, Differentiable ℂ (F0 t) := by
      intro t _
      have hg_diff : Differentiable ℂ g := by rw [hg_eq]; exact differentiable_evalCoeffVec _
      exact hg_diff.add (((differentiable_evalCoeffVec pApp).sub hg_diff).const_mul (t : ℂ))
    have hF0_0 : ∀ z : ℂ, ‖z‖ ≤ 1 → F0 0 z ≠ 0 := by
      intro z hz; simpa [F0] using hg_nz z hz
    have hF0_bdy : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ = 1 → (1 / 2 : ℝ) ≤ ‖F0 t z‖ := by
      intro t ht z hz
      have hrew : F0 t z = evalCoeffVec pApp z - (((1 - t : ℝ) : ℂ) * (evalCoeffVec pApp z - g z)) := by
        dsimp only [F0]; push_cast; ring
      rw [hrew]
      have htri := norm_sub_norm_le (evalCoeffVec pApp z) (((1 - t : ℝ) : ℂ) * (evalCoeffVec pApp z - g z))
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.2])] at htri
      have hmul : (1 - t) * ‖evalCoeffVec pApp z - g z‖ ≤ 1 * (1 / 2) :=
        mul_le_mul (by linarith [ht.1]) (hdist_g z hz) (norm_nonneg _) zero_le_one
      linarith [hp_bdy z hz]
    have hall := zero_free_and_lower_bound_of_homotopy zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
      hcont hdiff hF0_0 hF0_bdy
    intro z hz hzero
    have h1 := hall 1 (Set.right_mem_Icc.mpr zero_le_one) z hz
    have hF1 : F0 1 z = evalCoeffVec pApp z := by dsimp only [F0]; push_cast; ring
    rw [hF1, hzero, norm_zero] at h1
    linarith
  have herr_bdy := err_of_checkErrInt hD hQ herr f hf
  let F1 : ℝ → ℂ → ℂ := fun t z => evalCoeffVec pApp z + (t : ℂ) * (evalCoeffVec f z - evalCoeffVec pApp z)
  have hcont1 : Continuous (Function.uncurry F1) := by
    dsimp only [Function.uncurry, F1]
    have hc1' : Continuous (fun q : ℝ × ℂ => evalCoeffVec pApp q.2) :=
      (continuous_evalCoeffVec pApp).comp continuous_snd
    have hc2' : Continuous (fun q : ℝ × ℂ => evalCoeffVec f q.2) :=
      (continuous_evalCoeffVec f).comp continuous_snd
    have hct : Continuous (fun q : ℝ × ℂ => (q.1 : ℂ)) :=
      Complex.continuous_ofReal.comp continuous_fst
    exact hc1'.add (hct.mul (hc2'.sub hc1'))
  have hdiff1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, Differentiable ℂ (F1 t) := fun t _ =>
    (differentiable_evalCoeffVec pApp).add
      (((differentiable_evalCoeffVec f).sub (differentiable_evalCoeffVec pApp)).const_mul (t : ℂ))
  have hF1_0 : ∀ z : ℂ, ‖z‖ ≤ 1 → F1 0 z ≠ 0 := by
    intro z hz; simpa [F1] using hp_nz z hz
  have hF1_bdy : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ = 1 →
      (m - ((d + 1 : ℕ) : ℝ) / (D : ℝ)) ≤ ‖F1 t z‖ := by
    intro t ht z hz
    dsimp only [F1]
    have htri := norm_sub_norm_le (evalCoeffVec pApp z) (-((t : ℂ) * (evalCoeffVec f z - evalCoeffVec pApp z)))
    rw [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1] at htri
    have hmul : t * ‖evalCoeffVec f z - evalCoeffVec pApp z‖ ≤ 1 * (((d + 1 : ℕ) : ℝ) / (D : ℝ)) :=
      mul_le_mul ht.2 (herr_bdy z hz) (norm_nonneg _) zero_le_one
    linarith [hp_bdy z hz]
  have hall1 := zero_free_and_lower_bound_of_homotopy zero_lt_one
    (by linarith : (0 : ℝ) < m - ((d + 1 : ℕ) : ℝ) / (D : ℝ)) hcont1 hdiff1 hF1_0 hF1_bdy
  intro z hz
  have h1 := hall1 1 (Set.right_mem_Icc.mpr zero_le_one) z hz
  have hF1_1 : F1 1 z = evalCoeffVec f z := by dsimp only [F1]; push_cast; ring
  rw [hF1_1] at h1
  linarith

/-- **MASTER AFFINE-LINEAR BOX CERTIFICATION THEOREM** (used for all 6 Stage-1d leaves):
    Certifies `1 < ‖evalCoeffVec f_c z + δ * evalCoeffVec f_1 z‖` for ALL `‖δ‖ ≤ radHi`
    and ALL `‖z‖ ≤ 1` using pure-integer Fejér-Riesz + Young's inequality + homotopy! -/
private theorem cert_disk_gt_one_linear {d : ℕ} {D Dmu C2D Qfc Qp1 c1Scaled c2Num : ℤ}
    {m γ radHi : ℝ}
    (hD : (0 : ℝ) < (D : ℝ)) (hDmu : (0 : ℝ) < (Dmu : ℝ)) (hC2D : (0 : ℝ) < (C2D : ℝ))
    (hQfc : (0 : ℝ) < (Qfc : ℝ)) (hQp1 : (0 : ℝ) < (Qp1 : ℝ))
    (hm : 1 < m) (hγ : 0 < γ) (hrad : 0 ≤ radHi)
    (hmargin : 1 + ((d + 1 : ℕ) : ℝ) / (D : ℝ) + radHi * (((d + 1 : ℕ) : ℝ) / (D : ℝ)) < m)
    (hc1 : (1 + γ) * m ^ 2 ≤ (c1Scaled : ℝ) / ((C2D : ℝ) * (D : ℝ) ^ 2))
    (hc2 : (1 + 1 / γ) * radHi ^ 2 ≤ (c2Num : ℝ) / (C2D : ℝ))
    (numFcRe numFcIm numP1Re numP1Im : Fin (d + 1) → ℤ)
    (p p1 s : Fin (d + 1) → ZC) (μ : Fin d → ZC)
    (hchk : checkIntCert d D Dmu C2D p p1 s μ c1Scaled c2Num = true)
    (herr_fc : checkErrInt d D Qfc numFcRe numFcIm p = true)
    (herr_p1 : checkErrInt d D Qp1 numP1Re numP1Im p1 = true)
    (f_c f_1 : Fin (d + 1) → ℂ)
    (hfc : ∀ r : Fin (d + 1), f_c r = ⟨(numFcRe r : ℝ) / (Qfc : ℝ), (numFcIm r : ℝ) / (Qfc : ℝ)⟩)
    (hf1 : ∀ r : Fin (d + 1), f_1 r = ⟨(numP1Re r : ℝ) / (Qp1 : ℝ), (numP1Im r : ℝ) / (Qp1 : ℝ)⟩) :
    ∀ (δ : ℂ), ‖δ‖ ≤ radHi → ∀ z : ℂ, ‖z‖ ≤ 1 →
      1 < ‖evalCoeffVec f_c z + δ * evalCoeffVec f_1 z‖ := by
  rcases circle_bound_and_zero_free_of_checkIntCert hD hDmu hC2D hchk with ⟨hcircle, hdist_g, hg_nz⟩
  set pApp : Fin (d + 1) → ℂ := fun r => zcToC D (p r)
  set p1App : Fin (d + 1) → ℂ := fun r => zcToC D (p1 r)
  set g : ℂ → ℂ := fun z => zcToC D (p 0) * ∏ j : Fin d, (1 - zcToC Dmu (μ j) * z)
  -- Step 1: Pointwise circle lower bound `m + radHi * ‖p1App(z)‖ ≤ ‖pApp(z)‖`
  have hp_bdy_full : ∀ z : ℂ, ‖z‖ = 1 →
      m + radHi * ‖evalCoeffVec p1App z‖ ≤ ‖evalCoeffVec pApp z‖ := by
    intro z hz
    have hc := hcircle z hz
    have hy := sq_add_le_young (a := m) (b := radHi * ‖evalCoeffVec p1App z‖) hγ
    have hsq : (m + radHi * ‖evalCoeffVec p1App z‖) ^ 2 ≤ ‖evalCoeffVec pApp z‖ ^ 2 := by
      have hterm2 : (1 + 1 / γ) * (radHi * ‖evalCoeffVec p1App z‖) ^ 2 ≤
          ((c2Num : ℝ) / (C2D : ℝ)) * ‖evalCoeffVec p1App z‖ ^ 2 := by
        have hrew : (1 + 1 / γ) * (radHi * ‖evalCoeffVec p1App z‖) ^ 2 =
            ((1 + 1 / γ) * radHi ^ 2) * ‖evalCoeffVec p1App z‖ ^ 2 := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_right hc2 (sq_nonneg _)
      linarith
    exact le_of_sq_le_sq_nonneg (add_nonneg (by linarith) (mul_nonneg hrad (norm_nonneg _)))
      (norm_nonneg _) hsq
  have hp_bdy : ∀ z : ℂ, ‖z‖ = 1 → m ≤ ‖evalCoeffVec pApp z‖ := by
    intro z hz
    linarith [hp_bdy_full z hz, mul_nonneg hrad (norm_nonneg (evalCoeffVec p1App z))]
  -- Step 2: Zero-freeness of `pApp` on `‖z‖ ≤ 1` via homotopy from `g`
  have hp_nz : ∀ z : ℂ, ‖z‖ ≤ 1 → evalCoeffVec pApp z ≠ 0 := by
    have hg_eq : g = evalCoeffVec (fun i => zcToC (D * Dmu ^ d) (zcExpandRootProd Dmu (p 0) μ i)) := by
      funext z; exact (evalCoeffVec_zcExpandRootProd (ne_of_gt hDmu) (p 0) μ z).symm
    let F0 : ℝ → ℂ → ℂ := fun t z => g z + (t : ℂ) * (evalCoeffVec pApp z - g z)
    have hcont : Continuous (Function.uncurry F0) := by
      dsimp only [Function.uncurry, F0]
      have hc1' : Continuous (fun q : ℝ × ℂ => g q.2) := by
        rw [hg_eq]; exact (continuous_evalCoeffVec _).comp continuous_snd
      have hc2' : Continuous (fun q : ℝ × ℂ => evalCoeffVec pApp q.2) :=
        (continuous_evalCoeffVec pApp).comp continuous_snd
      have hct : Continuous (fun q : ℝ × ℂ => (q.1 : ℂ)) :=
        Complex.continuous_ofReal.comp continuous_fst
      exact hc1'.add (hct.mul (hc2'.sub hc1'))
    have hdiff : ∀ t ∈ Set.Icc (0 : ℝ) 1, Differentiable ℂ (F0 t) := by
      intro t _
      have hg_diff : Differentiable ℂ g := by rw [hg_eq]; exact differentiable_evalCoeffVec _
      exact hg_diff.add (((differentiable_evalCoeffVec pApp).sub hg_diff).const_mul (t : ℂ))
    have hF0_0 : ∀ z : ℂ, ‖z‖ ≤ 1 → F0 0 z ≠ 0 := by
      intro z hz; simpa [F0] using hg_nz z hz
    have hF0_bdy : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ = 1 → (1 / 2 : ℝ) ≤ ‖F0 t z‖ := by
      intro t ht z hz
      have hrew : F0 t z = evalCoeffVec pApp z - (((1 - t : ℝ) : ℂ) * (evalCoeffVec pApp z - g z)) := by
        dsimp only [F0]; push_cast; ring
      rw [hrew]
      have htri := norm_sub_norm_le (evalCoeffVec pApp z) (((1 - t : ℝ) : ℂ) * (evalCoeffVec pApp z - g z))
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.2])] at htri
      have hmul : (1 - t) * ‖evalCoeffVec pApp z - g z‖ ≤ 1 * (1 / 2) :=
        mul_le_mul (by linarith [ht.1]) (hdist_g z hz) (norm_nonneg _) zero_le_one
      linarith [hp_bdy z hz]
    have hall := zero_free_and_lower_bound_of_homotopy zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
      hcont hdiff hF0_0 hF0_bdy
    intro z hz hzero
    have h1 := hall 1 (Set.right_mem_Icc.mpr zero_le_one) z hz
    have hF1 : F0 1 z = evalCoeffVec pApp z := by dsimp only [F0]; push_cast; ring
    rw [hF1, hzero, norm_zero] at h1
    linarith
  -- Step 3: Homotopy from `pApp` to `f_c + δ * f_1`
  have herr_fc_bdy := err_of_checkErrInt hD hQfc herr_fc f_c hfc
  have herr_p1_bdy := err_of_checkErrInt hD hQp1 herr_p1 f_1 hf1
  intro δ hδ
  let Ptarget : ℂ → ℂ := fun z => evalCoeffVec f_c z + δ * evalCoeffVec f_1 z
  let F1 : ℝ → ℂ → ℂ := fun t z => evalCoeffVec pApp z + (t : ℂ) * (Ptarget z - evalCoeffVec pApp z)
  have hPt_cont : Continuous Ptarget :=
    (continuous_evalCoeffVec f_c).add (continuous_const.mul (continuous_evalCoeffVec f_1))
  have hPt_diff : Differentiable ℂ Ptarget :=
    (differentiable_evalCoeffVec f_c).add ((differentiable_evalCoeffVec f_1).const_mul δ)
  have hcont1 : Continuous (Function.uncurry F1) := by
    dsimp only [Function.uncurry, F1]
    have hc1' : Continuous (fun q : ℝ × ℂ => evalCoeffVec pApp q.2) :=
      (continuous_evalCoeffVec pApp).comp continuous_snd
    have hc2' : Continuous (fun q : ℝ × ℂ => Ptarget q.2) := hPt_cont.comp continuous_snd
    have hct : Continuous (fun q : ℝ × ℂ => (q.1 : ℂ)) :=
      Complex.continuous_ofReal.comp continuous_fst
    exact hc1'.add (hct.mul (hc2'.sub hc1'))
  have hdiff1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, Differentiable ℂ (F1 t) := fun t _ =>
    (differentiable_evalCoeffVec pApp).add ((hPt_diff.sub (differentiable_evalCoeffVec pApp)).const_mul (t : ℂ))
  have hF1_0 : ∀ z : ℂ, ‖z‖ ≤ 1 → F1 0 z ≠ 0 := by
    intro z hz; simpa [F1] using hp_nz z hz
  set eps : ℝ := ((d + 1 : ℕ) : ℝ) / (D : ℝ) + radHi * (((d + 1 : ℕ) : ℝ) / (D : ℝ))
  have hF1_bdy : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ = 1 → (m - eps) ≤ ‖F1 t z‖ := by
    intro t ht z hz
    dsimp only [F1]
    have htri := norm_sub_norm_le (evalCoeffVec pApp z) (-((t : ℂ) * (Ptarget z - evalCoeffVec pApp z)))
    rw [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1] at htri
    have hdiff_le : ‖Ptarget z - evalCoeffVec pApp z‖ ≤ eps + radHi * ‖evalCoeffVec p1App z‖ := by
      have hdecomp : Ptarget z - evalCoeffVec pApp z =
          (evalCoeffVec f_c z - evalCoeffVec pApp z) +
          (δ * (evalCoeffVec f_1 z - evalCoeffVec p1App z) + δ * evalCoeffVec p1App z) := by
        dsimp only [Ptarget]; ring
      rw [hdecomp]
      have h1 := norm_add_le (evalCoeffVec f_c z - evalCoeffVec pApp z)
        (δ * (evalCoeffVec f_1 z - evalCoeffVec p1App z) + δ * evalCoeffVec p1App z)
      have h2 := norm_add_le (δ * (evalCoeffVec f_1 z - evalCoeffVec p1App z)) (δ * evalCoeffVec p1App z)
      rw [norm_mul, norm_mul] at h2
      have h3 : ‖δ‖ * ‖evalCoeffVec f_1 z - evalCoeffVec p1App z‖ ≤ radHi * (((d + 1 : ℕ) : ℝ) / (D : ℝ)) :=
        mul_le_mul hδ (herr_p1_bdy z hz) (norm_nonneg _) hrad
      have h4 : ‖δ‖ * ‖evalCoeffVec p1App z‖ ≤ radHi * ‖evalCoeffVec p1App z‖ :=
        mul_le_mul_of_nonneg_right hδ (norm_nonneg _)
      have h5 := herr_fc_bdy z hz
      dsimp only [eps]
      linarith
    have hmul : t * ‖Ptarget z - evalCoeffVec pApp z‖ ≤ 1 * (eps + radHi * ‖evalCoeffVec p1App z‖) :=
      mul_le_mul ht.2 hdiff_le (norm_nonneg _) zero_le_one
    linarith [hp_bdy_full z hz]
  have hall1 := zero_free_and_lower_bound_of_homotopy zero_lt_one
    (by dsimp only [eps]; linarith : (0 : ℝ) < m - eps) hcont1 hdiff1 hF1_0 hF1_bdy
  intro z hz
  have h1 := hall1 1 (Set.right_mem_Icc.mpr zero_le_one) z hz
  have hF1_1 : F1 1 z = Ptarget z := by dsimp only [F1]; push_cast; ring
  rw [hF1_1] at h1
  dsimp only [Ptarget, eps] at h1 ⊢
  linarith

/-! ### Part 4: Exact Formulas for `k = 0` (Stage 1b) and `k = 1` (Stage 1d) Polynomials -/

private lemma one_div_sub_one_div {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    1 / a - 1 / b = (b - a) / (a * b) := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  rw [eq_div_iff hab]
  calc (1 / a - 1 / b) * (a * b)
      = (a * (1 / a)) * b - (b * (1 / b)) * a := by ring
    _ = 1 * b - 1 * a := by rw [mul_one_div_cancel ha, mul_one_div_cancel hb]
    _ = b - a := by ring

private lemma kvarSlotCoeff_11_1 (r : ℕ) :
    kvarSlotCoeff 11 1 (prependOne (Fin.elim0 : Fin 0 → ℂ)) 0 r =
      (11 : ℂ) * (-1 : ℂ) ^ r / (((r + 1 : ℕ) : ℂ) * ((r + 2 : ℕ) : ℂ)) := by
  unfold kvarSlotCoeff
  have hu0 : prependOne (Fin.elim0 : Fin 0 → ℂ) 0 = 1 := prependOne_zero _
  rw [hu0, one_pow, div_one]
  have hfun : (fun j : Fin 1 => prependOne (Fin.elim0 : Fin 0 → ℂ) j / 1) = fun _ => (1 : ℂ) := by
    funext j; fin_cases j; simp [hu0]
  rw [hfun, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have he0 : elemSym 1 (fun _ => (1 : ℂ)) 0 = 1 := rfl
  have he1 : elemSym 1 (fun _ => (1 : ℂ)) 1 = 1 := by simp [elemSym]
  rw [he0, he1, mul_one, mul_one]
  have ha : (((r + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb : (((r + 2 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiff : ((r + 2 : ℕ) : ℂ) - ((r + 1 : ℕ) : ℂ) = 1 := by push_cast; ring
  have hsum : (-1 : ℂ) ^ (r + 0) / ((r + 0 + 1 : ℕ) : ℂ) +
      (-1 : ℂ) ^ (r + 1) / ((r + 1 + 1 : ℕ) : ℂ) =
      (-1 : ℂ) ^ r * (1 / ((r + 1 : ℕ) : ℂ) - 1 / ((r + 2 : ℕ) : ℂ)) := by
    rw [Nat.add_zero, pow_succ]; ring
  rw [hsum, one_div_sub_one_div ha hb, hdiff]
  ring

private lemma kvarSlotCoeff_11_2 (v : ℂ) (r : ℕ) :
    kvarSlotCoeff 11 2 (prependOne (fun _ : Fin 1 => v)) 0 r =
      (11 : ℂ) * (-1 : ℂ) ^ r / (((r + 1 : ℕ) : ℂ) * ((r + 2 : ℕ) : ℂ)) -
      v * ((11 : ℂ) * (-1 : ℂ) ^ r / (((r + 2 : ℕ) : ℂ) * ((r + 3 : ℕ) : ℂ))) := by
  unfold kvarSlotCoeff
  have hu0 : prependOne (fun _ : Fin 1 => v) 0 = 1 := prependOne_zero _
  have hu1 : prependOne (fun _ : Fin 1 => v) 1 = v := prependOne_succ (fun _ : Fin 1 => v) 0
  rw [hu0, one_pow, div_one]
  set w : Fin 2 → ℂ := fun j => prependOne (fun _ : Fin 1 => v) j / 1
  have hw0 : w 0 = 1 := by simp [w, hu0]
  have hw1 : w 1 = v := by simp [w, hu1]
  have he0 : elemSym 2 w 0 = 1 := rfl
  have he1 : elemSym 2 w 1 = 1 + v := by
    have h1 : elemSym 2 w 1 = ∑ i : Fin 2, w i := elemSym_one_right 2 w
    have hf0 : (Fin.last 0 : Fin 1).castSucc = (0 : Fin 2) := rfl
    have hf1 : (Fin.last 1 : Fin 2) = 1 := rfl
    rw [h1, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, hf0, hf1]
    simp [hw0, hw1]
  have he2 : elemSym 2 w 2 = v := by
    change elemSym 1 (fun i => w i.castSucc) 2 + w (Fin.last 1) * elemSym 1 (fun i => w i.castSucc) 1 = v
    have h12 : elemSym 1 (fun i => w i.castSucc) 2 = 0 := elemSym_eq_zero_of_lt 1 _ 2 (by omega)
    have h11 : elemSym 1 (fun i => w i.castSucc) 1 = w 0 := by
      have hf0 : (Fin.last 0 : Fin 1).castSucc = (0 : Fin 2) := rfl
      rw [elemSym_one_right, Fin.sum_univ_castSucc, hf0]; simp
    have hlast : (Fin.last 1 : Fin 2) = 1 := rfl
    rw [h12, h11, hlast, hw0, hw1]; ring
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  change (11 : ℂ) * (((-1 : ℂ) ^ (r + 0) / ((r + 0 + 1 : ℕ) : ℂ)) * elemSym 2 w 0 +
      ((-1 : ℂ) ^ (r + 1) / ((r + 1 + 1 : ℕ) : ℂ)) * elemSym 2 w 1 +
      ((-1 : ℂ) ^ (r + 2) / ((r + 2 + 1 : ℕ) : ℂ)) * elemSym 2 w 2) = _
  rw [he0, he1, he2]
  have ha : (((r + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb : (((r + 2 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc : (((r + 3 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiff1 : ((r + 2 : ℕ) : ℂ) - ((r + 1 : ℕ) : ℂ) = 1 := by push_cast; ring
  have hdiff2 : ((r + 3 : ℕ) : ℂ) - ((r + 2 : ℕ) : ℂ) = 1 := by push_cast; ring
  have hrew :
      ((-1 : ℂ) ^ (r + 0) / ((r + 0 + 1 : ℕ) : ℂ)) * 1 +
        ((-1 : ℂ) ^ (r + 1) / ((r + 1 + 1 : ℕ) : ℂ)) * (1 + v) +
        ((-1 : ℂ) ^ (r + 2) / ((r + 2 + 1 : ℕ) : ℂ)) * v =
      (-1 : ℂ) ^ r * (1 / ((r + 1 : ℕ) : ℂ) - 1 / ((r + 2 : ℕ) : ℂ)) -
        v * ((-1 : ℂ) ^ r * (1 / ((r + 2 : ℕ) : ℂ) - 1 / ((r + 3 : ℕ) : ℂ))) := by
    have hp1 : (-1 : ℂ) ^ (r + 1) = -((-1 : ℂ) ^ r) := by rw [pow_succ]; ring
    have hp2 : (-1 : ℂ) ^ (r + 2) = (-1 : ℂ) ^ r := by rw [pow_add]; ring
    have h2 : r + 1 + 1 = r + 2 := by omega
    have h3 : r + 2 + 1 = r + 3 := by omega
    rw [Nat.add_zero, h2, h3, hp1, hp2]; ring
  rw [hrew, one_div_sub_one_div ha hb, one_div_sub_one_div hb hc, hdiff1, hdiff2]
  ring

/-- Helper: monotonicity of `BoxNodeClosed` in the tail radius `R`. -/
private lemma boxNodeClosed_mono_R {k m : ℕ} {hkm : (k + 1) + m = 10}
    {boxes : Fin k → PolarBox} {R R' : ℝ} {ordFrom : ℕ} {reqOut reqW1 : Bool}
    (hRR' : R ≤ R') (h : BoxNodeClosed hkm boxes R' ordFrom reqOut reqW1) :
    BoxNodeClosed hkm boxes R ordFrom reqOut reqW1 := by
  intro v z hv hz hord htail hout hw1
  exact h v z hv (fun t => le_trans (hz t) hRR') hord htail hout hw1

/-- Helper: enlarging a single box at `k = 1` preserves `BoxNodeClosed`. -/
private lemma boxNodeClosed_subbox_k1 {B B' : PolarBox} {R : ℝ}
    {ordFrom : ℕ} {reqOut reqW1 : Bool}
    (hq : B.q = B'.q) (hrlo : B'.rLo ≤ B.rLo) (hrhi : B.rHi ≤ B'.rHi)
    (htlo : B'.tLo ≤ B.tLo) (hthi : B.tHi ≤ B'.tHi)
    (h : BoxNodeClosed (show (1 + 1) + 8 = 10 by omega) (fun _ : Fin 1 => B') R ordFrom reqOut reqW1) :
    BoxNodeClosed (show (1 + 1) + 8 = 10 by omega) (fun _ : Fin 1 => B) R ordFrom reqOut reqW1 := by
  intro v z hv hz hord htail hout hw1
  apply h v z _ hz hord htail hout hw1
  intro i
  rcases hv i with ⟨r, t, h1, h2, h3, h4, h5⟩
  exact ⟨r, t, le_trans hrlo h1, le_trans h2 hrhi, le_trans htlo h3, le_trans h4 hthi, by rwa [← hq]⟩

/-! ### Part 5: Exact Dyadic Grid Definitions (Bit-for-Bit Match with `verifier/src/main.rs`) -/

/-- Exact dyadic grid scale `S = 2^20 = 1,048,576`. -/
def scaleI : ℕ := 1048576

/-- Exact Stage-1b radial threshold `R1b = 734,003 / 2^20 ≈ 0.70`. -/
def r1bI : ℕ := 734003
noncomputable def R1b : ℝ := (r1bI : ℝ) / (scaleI : ℝ)

/-- Exact Stage-1d radial threshold `R1d = 681,574 / 2^20 ≈ 0.65`. -/
def r1dI : ℕ := 681574
noncomputable def R1d : ℝ := (r1dI : ℝ) / (scaleI : ℝ)

/-- Construct a continuous `PolarBox` from exact integer dyadic coordinates (units of `1 / 2^20`). -/
noncomputable def polarBoxOfDyadic (q : Fin 4) (rLo rHi tLo tHi : ℕ) : PolarBox :=
  ⟨q, (rLo : ℝ) / (scaleI : ℝ), (rHi : ℝ) / (scaleI : ℝ),
      (tLo : ℝ) / (scaleI : ℝ), (tHi : ℝ) / (scaleI : ℝ)⟩

/-- Exact `4`-way integer grid endpoint matching `split_grid` in `verifier/src/geometry.rs`. -/
def grid4End (lo hi : ℕ) (i : ℕ) : ℕ :=
  lo + ((hi - lo) * i) / 4

/-- First boxed variable `B₁` of task `tid : Fin 2048` (`tasks/tid_0000.bin .. tasks/tid_2047.bin`). -/
noncomputable def taskBox1 (tid : Fin 2048) : PolarBox :=
  let q1 : Fin 4 := ⟨(tid.val / 1024) % 2, by omega⟩
  let ir1 : ℕ := (tid.val / 256) % 4
  let it1 : ℕ := (tid.val / 64) % 4
  polarBoxOfDyadic q1
    (grid4End r1bI scaleI ir1) (grid4End r1bI scaleI (ir1 + 1))
    (grid4End 0 scaleI it1) (grid4End 0 scaleI (it1 + 1))

/-- Second boxed variable `B₂` of task `tid : Fin 2048` (`tasks/tid_0000.bin .. tasks/tid_2047.bin`). -/
noncomputable def taskBox2 (tid : Fin 2048) : PolarBox :=
  let ir1 : ℕ := (tid.val / 256) % 4
  let r1Hi : ℕ := grid4End r1bI scaleI (ir1 + 1)
  let q2 : Fin 4 := ⟨(tid.val / 16) % 4, by omega⟩
  let ir2 : ℕ := (tid.val / 4) % 4
  let it2 : ℕ := tid.val % 4
  polarBoxOfDyadic q2
    (grid4End r1dI r1Hi ir2) (grid4End r1dI r1Hi (ir2 + 1))
    (grid4End 0 scaleI it2) (grid4End 0 scaleI (it2 + 1))

/-- Exact 2-box tuple `[taskBox1 tid, taskBox2 tid]` for task `tid : Fin 2048`. -/
noncomputable def taskBoxes (tid : Fin 2048) : Fin 2 → PolarBox :=
  fun i => if i.val = 0 then taskBox1 tid else taskBox2 tid

/-! ### Part 6: Pure-Kernel Proof of Stage 1b (`stage1b.bin` — 0-var GWS leaf) -/

private def Q1b : ℤ := 10000000000

private def a1bNum : Fin 10 → ℤ
  | ⟨0, _⟩ => 55000000000
  | ⟨1, _⟩ => -115500000000
  | ⟨2, _⟩ => 161700000000
  | ⟨3, _⟩ => -158466000000
  | ⟨4, _⟩ => 110926200000
  | ⟨5, _⟩ => -55463100000
  | ⟨6, _⟩ => 19412085000
  | ⟨7, _⟩ => -4529486500
  | ⟨8, _⟩ => 634128110
  | ⟨9, _⟩ => -40353607

private def stage1bPInt : Fin 10 → ZC
  | ⟨0, _⟩ => (55000, 0) | ⟨1, _⟩ => (-115500, 0) | ⟨2, _⟩ => (161700, 0)
  | ⟨3, _⟩ => (-158466, 0) | ⟨4, _⟩ => (110926, 0) | ⟨5, _⟩ => (-55463, 0)
  | ⟨6, _⟩ => (19412, 0) | ⟨7, _⟩ => (-4529, 0) | ⟨8, _⟩ => (634, 0)
  | ⟨9, _⟩ => (-40, 0)

private def stage1bMus : Fin 9 → ZC
  | ⟨0, _⟩ => (49, 0) | ⟨1, _⟩ => (54, -48) | ⟨2, _⟩ => (66, -22)
  | ⟨3, _⟩ => (48, -86) | ⟨4, _⟩ => (17, -174) | ⟨5, _⟩ => (66, 22)
  | ⟨6, _⟩ => (54, 48) | ⟨7, _⟩ => (48, 86) | ⟨8, _⟩ => (17, 174)

private def stage1bSInt : Fin 10 → ZC
  | ⟨0, _⟩ => (-52, 0) | ⟨1, _⟩ => (809, 0) | ⟨2, _⟩ => (-5656, 0)
  | ⟨3, _⟩ => (23573, 0) | ⟨4, _⟩ => (-64922, 0) | ⟨5, _⟩ => (123639, 0)
  | ⟨6, _⟩ => (-165423, 0) | ⟨7, _⟩ => (154944, 0) | ⟨8, _⟩ => (-100197, 0)
  | ⟨9, _⟩ => (42378, 0)

private lemma a1bNum_spec :
    allFin (fun r : Fin 10 =>
      decide (a1bNum r * (((r.val + 1) * (r.val + 2) : ℕ) : ℤ) * (10 : ℤ) ^ r.val =
        (Nat.choose 9 r.val : ℤ) * (7 : ℤ) ^ r.val * 11 * (-1 : ℤ) ^ r.val * Q1b)) = true := by
  decide

private lemma stage1b_cert_ok :
    checkIntCert 9 10000 200 1 stage1bPInt (fun _ => (0, 0)) stage1bSInt stage1bMus 102010000 0 = true := by
  decide

private lemma stage1b_err_ok :
    checkErrInt 9 10000 Q1b a1bNum (fun _ => 0) stage1bPInt = true := by
  decide

/-- **STAGE 1b PURE-KERNEL THEOREM** (discharges `hStage1b` / `stage1b.bin` completely inside Lean 4):
    For every `z : Fin 9 → ℂ` with `∀ t, ‖z t‖ ≤ R1b = 734,003 / 2^20`, there exists `j : Fin 10`
    such that `1 < ‖11 * Q_j(1, z_0, ..., z_8)‖`. -/
theorem stage1b_closed :
    BoxNodeClosed (show (0 + 1) + 9 = 10 by omega)
      (Fin.elim0 : Fin 0 → PolarBox) R1b 0 true false := by
  have hR_le : R1b ≤ (7 / 10 : ℝ) := by unfold R1b r1bI scaleI; norm_num
  apply boxNodeClosed_mono_R hR_le
  intro v z _ hz _ _ _ _
  have hv_eq : v = Fin.elim0 := funext fun i => Fin.elim0 i
  rw [hv_eq]
  have hα : ∑ i : Fin 1, ‖(fun _ : Fin 1 => (1 : ℂ)) i‖ ≤ 1 := by simp
  apply kvar_gws_combo_exceeds_one (n := 11) (by omega) (show (0 + 1) + 9 = 10 by omega)
    (by omega) (by norm_num : (0 : ℝ) < 7 / 10) (prependOne (Fin.elim0 : Fin 0 → ℂ)) z hz
    (fun _ => 1) hα
  have hcoeff : ∀ r : Fin 10,
      kvarComboPolyVec 11 1 9 (7 / 10) (prependOne (Fin.elim0 : Fin 0 → ℂ)) (fun _ => 1) r =
        ⟨(a1bNum r : ℝ) / (Q1b : ℝ), (0 : ℝ) / (Q1b : ℝ)⟩ := by
    intro r
    have hsp := allFin_true a1bNum_spec r
    simp only [decide_eq_true_eq] at hsp
    have hsp_c :
        (a1bNum r : ℂ) * (((r.val + 1 : ℕ) : ℂ) * ((r.val + 2 : ℕ) : ℂ)) * (10 : ℂ) ^ r.val =
        (Nat.choose 9 r.val : ℂ) * (7 : ℂ) ^ r.val * 11 * (-1 : ℂ) ^ r.val * (Q1b : ℂ) := by
      have hc : ((a1bNum r * (((r.val + 1) * (r.val + 2) : ℕ) : ℤ) * (10 : ℤ) ^ r.val : ℤ) : ℂ) =
          (((Nat.choose 9 r.val : ℤ) * (7 : ℤ) ^ r.val * 11 * (-1 : ℤ) ^ r.val * Q1b : ℤ) : ℂ) := by
        exact_mod_cast hsp
      push_cast at hc; exact hc
    have hQ_ne : (Q1b : ℂ) ≠ 0 := by unfold Q1b; norm_num
    have hd1 : (((r.val + 1 : ℕ) : ℂ) * ((r.val + 2 : ℕ) : ℂ)) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
    have hd2 : (10 : ℂ) ^ r.val ≠ 0 := pow_ne_zero r.val (by norm_num)
    have hval : kvarComboPolyVec 11 1 9 (7 / 10) (prependOne (Fin.elim0 : Fin 0 → ℂ)) (fun _ => 1) r =
        (a1bNum r : ℂ) / (Q1b : ℂ) := by
      unfold kvarComboPolyVec
      have hsum1 :
          (∑ i : Fin 1, (1 : ℂ) * kvarSlotCoeff 11 1 (prependOne (Fin.elim0 : Fin 0 → ℂ)) i r.val) =
          kvarSlotCoeff 11 1 (prependOne (Fin.elim0 : Fin 0 → ℂ)) 0 r.val := by
        rw [Fin.sum_univ_castSucc]
        have hf0 : (Fin.last 0 : Fin 1) = 0 := rfl
        rw [hf0]; simp
      rw [hsum1, kvarSlotCoeff_11_1]
      have h710 : (((7 / 10 : ℝ) : ℂ)) ^ r.val = (7 : ℂ) ^ r.val / (10 : ℂ) ^ r.val := by
        push_cast; exact div_pow 7 10 r.val
      rw [h710]
      symm
      rw [div_eq_iff hQ_ne]
      have hmul : ((a1bNum r : ℂ)) * ((((r.val + 1 : ℕ) : ℂ) * ((r.val + 2 : ℕ) : ℂ)) * (10 : ℂ) ^ r.val) =
          ((Nat.choose 9 r.val : ℂ) * ((7 : ℂ) ^ r.val / (10 : ℂ) ^ r.val) *
            ((11 : ℂ) * (-1 : ℂ) ^ r.val / (((r.val + 1 : ℕ) : ℂ) * ((r.val + 2 : ℕ) : ℂ))) * (Q1b : ℂ)) *
            ((((r.val + 1 : ℕ) : ℂ) * ((r.val + 2 : ℕ) : ℂ)) * (10 : ℂ) ^ r.val) := by
        calc (a1bNum r : ℂ) * ((((r.val + 1 : ℕ) : ℂ) * ((r.val + 2 : ℕ) : ℂ)) * (10 : ℂ) ^ r.val)
            = (a1bNum r : ℂ) * (((r.val + 1 : ℕ) : ℂ) * ((r.val + 2 : ℕ) : ℂ)) * (10 : ℂ) ^ r.val := by ring
          _ = (Nat.choose 9 r.val : ℂ) * (7 : ℂ) ^ r.val * 11 * (-1 : ℂ) ^ r.val * (Q1b : ℂ) := hsp_c
          _ = (Nat.choose 9 r.val : ℂ) * (((7 : ℂ) ^ r.val / (10 : ℂ) ^ r.val) * (10 : ℂ) ^ r.val) *
              (((11 : ℂ) * (-1 : ℂ) ^ r.val / (((r.val + 1 : ℕ) : ℂ) * ((r.val + 2 : ℕ) : ℂ))) *
                (((r.val + 1 : ℕ) : ℂ) * ((r.val + 2 : ℕ) : ℂ))) * (Q1b : ℂ) := by
              rw [div_mul_cancel₀ _ hd2, div_mul_cancel₀ _ hd1]
          _ = _ := by ring
      exact mul_right_cancel₀ (mul_ne_zero hd1 hd2) hmul
    rw [hval]
    apply Complex.ext
    · rw [← Complex.ofReal_intCast, ← Complex.ofReal_intCast, ← Complex.ofReal_div, Complex.ofReal_re]
    · rw [← Complex.ofReal_intCast, ← Complex.ofReal_intCast, ← Complex.ofReal_div, Complex.ofReal_im]; simp
  exact cert_disk_gt_one_const
    (D := 10000) (Dmu := 200) (Q := Q1b) (c1Scaled := 102010000) (m := 101 / 100)
    (by norm_num) (by norm_num) (by unfold Q1b; norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    a1bNum (fun _ => 0) stage1bPInt stage1bSInt stage1bMus
    stage1b_cert_ok stage1b_err_ok _ hcoeff

/-! ### Part 7: Pure-Kernel Proof of Stage 1d (`stage1d_q0.bin` & `stage1d_q1.bin` — 6 leaves + 4 splits) -/

private def Q1d : ℤ := 2304000000000

private def p0Num1d : Fin 9 → ℤ
  | ⟨0, _⟩ => 12672000000000
  | ⟨1, _⟩ => -21964800000000
  | ⟨2, _⟩ => 24984960000000
  | ⟨3, _⟩ => -19488268800000
  | ⟨4, _⟩ => 10556145600000
  | ⟨5, _⟩ => -3920854080000
  | ⟨6, _⟩ => 955708182000
  | ⟨7, _⟩ => -138046737400
  | ⟨8, _⟩ => 8973037931

private def p1Num1d : Fin 9 → ℤ
  | ⟨0, _⟩ => -4224000000000
  | ⟨1, _⟩ => 10982400000000
  | ⟨2, _⟩ => -14990976000000
  | ⟨3, _⟩ => 12992179200000
  | ⟨4, _⟩ => -7540104000000
  | ⟨5, _⟩ => 2940640560000
  | ⟨6, _⟩ => -743328586000
  | ⟨7, _⟩ => 110437389920
  | ⟨8, _⟩ => -7341576489

private def p1Int1d : Fin 9 → ZC
  | ⟨0, _⟩ => (-18333, 0) | ⟨1, _⟩ => (47667, 0) | ⟨2, _⟩ => (-65065, 0)
  | ⟨3, _⟩ => (56390, 0) | ⟨4, _⟩ => (-32726, 0) | ⟨5, _⟩ => (12763, 0)
  | ⟨6, _⟩ => (-3226, 0) | ⟨7, _⟩ => (479, 0) | ⟨8, _⟩ => (-32, 0)

private lemma p0Num1d_spec :
    allFin (fun r : Fin 9 =>
      decide (p0Num1d r * (((r.val + 1) * (r.val + 2) : ℕ) : ℤ) * (20 : ℤ) ^ r.val =
        (Nat.choose 8 r.val : ℤ) * (13 : ℤ) ^ r.val * 11 * (-1 : ℤ) ^ r.val * Q1d)) = true := by
  decide

private lemma p1Num1d_spec :
    allFin (fun r : Fin 9 =>
      decide (p1Num1d r * (((r.val + 2) * (r.val + 3) : ℕ) : ℤ) * (20 : ℤ) ^ r.val =
        -((Nat.choose 8 r.val : ℤ) * (13 : ℤ) ^ r.val * 11 * (-1 : ℤ) ^ r.val * Q1d))) = true := by
  decide

private lemma p1Int1d_err_ok :
    checkErrInt 8 10000 Q1d p1Num1d (fun _ => 0) p1Int1d = true := by
  decide

/-- Pure-`Q_0` slot weight vector `α = (1, 0)` matching every leaf of `stage1d_q0.bin` & `stage1d_q1.bin`. -/
private def alpha10 : Fin 2 → ℂ := fun i => if i = 0 then 1 else 0

private lemma stage1d_leaf_of_int_cert
    {B : PolarBox} (hB : B.Valid)
    {vcReNum vcImNum vcDen : ℤ} (hvcDen : (0 : ℝ) < (vcDen : ℝ))
    (hcenter : B.center = ⟨(vcReNum : ℝ) / (vcDen : ℝ), (vcImNum : ℝ) / (vcDen : ℝ)⟩)
    {radHi γ : ℝ} (hrad : 0 ≤ radHi) (hγ : 0 < γ) (hradSq : B.radiusSq ≤ radHi ^ 2)
    {c1Scaled c2Num : ℤ}
    (hmargin : 1 + (9 : ℝ) / 10000 + radHi * ((9 : ℝ) / 10000) < 101 / 100)
    (hc1 : (1 + γ) * (101 / 100 : ℝ) ^ 2 ≤ (c1Scaled : ℝ) / ((10000 : ℝ) * (10000 : ℝ) ^ 2))
    (hc2 : (1 + 1 / γ) * radHi ^ 2 ≤ (c2Num : ℝ) / 10000)
    (pInt sInt : Fin 9 → ZC) (mus : Fin 8 → ZC)
    (hchk : checkIntCert 8 10000 200 10000 pInt p1Int1d sInt mus c1Scaled c2Num = true)
    (herr : checkErrInt 8 10000 (Q1d * vcDen)
      (fun r => p0Num1d r * vcDen + vcReNum * p1Num1d r)
      (fun r => vcImNum * p1Num1d r) pInt = true) :
    BoxNodeClosed (show (1 + 1) + 8 = 10 by omega)
      (fun _ : Fin 1 => B) (13 / 20 : ℝ) 0 true false := by
  intro v z hv hz _ _ _ _
  have hα : ∑ i : Fin 2, ‖alpha10 i‖ ≤ 1 := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hf0 : (Fin.last 0 : Fin 1).castSucc = (0 : Fin 2) := rfl
    have hf1 : (Fin.last 1 : Fin 2) = 1 := rfl
    rw [hf0, hf1]
    simp [alpha10]
  apply kvar_gws_combo_exceeds_one (n := 11) (by omega) (show (1 + 1) + 8 = 10 by omega)
    (by omega) (by norm_num : (0 : ℝ) < 13 / 20) (prependOne v) z hz alpha10 hα
  -- Express `kvarComboPolyVec 11 2 8 (13/20) (prependOne v) alpha10` as `f_c + (v 0 - B.center) * f_1`
  set f_c : Fin 9 → ℂ := fun r =>
    ⟨((p0Num1d r * vcDen + vcReNum * p1Num1d r : ℤ) : ℝ) / ((Q1d * vcDen : ℤ) : ℝ),
     ((vcImNum * p1Num1d r : ℤ) : ℝ) / ((Q1d * vcDen : ℤ) : ℝ)⟩
  set f_1 : Fin 9 → ℂ := fun r =>
    ⟨(p1Num1d r : ℝ) / (Q1d : ℝ), (0 : ℝ) / (Q1d : ℝ)⟩
  have hQ1d_pos : (0 : ℝ) < (Q1d : ℝ) := by unfold Q1d; norm_num
  have hQ1d_ne : (Q1d : ℂ) ≠ 0 := by unfold Q1d; norm_num
  have hQ1d_r_ne : (Q1d : ℝ) ≠ 0 := ne_of_gt hQ1d_pos
  have hvcDen_r_ne : (vcDen : ℝ) ≠ 0 := ne_of_gt hvcDen
  have hpoly_eq : ∀ ζ : ℂ,
      evalCoeffVec (kvarComboPolyVec 11 2 8 (13 / 20) (prependOne v) alpha10) ζ =
        evalCoeffVec f_c ζ + (v 0 - B.center) * evalCoeffVec f_1 ζ := by
    intro ζ
    unfold evalCoeffVec
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro r _
    have hsp0 := allFin_true p0Num1d_spec r
    have hsp1 := allFin_true p1Num1d_spec r
    simp only [decide_eq_true_eq] at hsp0 hsp1
    have hsp0_c :
        (p0Num1d r : ℂ) * (((r.val + 1 : ℕ) : ℂ) * ((r.val + 2 : ℕ) : ℂ)) * (20 : ℂ) ^ r.val =
        (Nat.choose 8 r.val : ℂ) * (13 : ℂ) ^ r.val * 11 * (-1 : ℂ) ^ r.val * (Q1d : ℂ) := by
      have hc : ((p0Num1d r * (((r.val + 1) * (r.val + 2) : ℕ) : ℤ) * (20 : ℤ) ^ r.val : ℤ) : ℂ) =
          (((Nat.choose 8 r.val : ℤ) * (13 : ℤ) ^ r.val * 11 * (-1 : ℤ) ^ r.val * Q1d : ℤ) : ℂ) := by
        exact_mod_cast hsp0
      push_cast at hc; exact hc
    have hsp1_c :
        (p1Num1d r : ℂ) * (((r.val + 2 : ℕ) : ℂ) * ((r.val + 3 : ℕ) : ℂ)) * (20 : ℂ) ^ r.val =
        -((Nat.choose 8 r.val : ℂ) * (13 : ℂ) ^ r.val * 11 * (-1 : ℂ) ^ r.val * (Q1d : ℂ)) := by
      have hc : ((p1Num1d r * (((r.val + 2) * (r.val + 3) : ℕ) : ℤ) * (20 : ℤ) ^ r.val : ℤ) : ℂ) =
          (-((Nat.choose 8 r.val : ℤ) * (13 : ℤ) ^ r.val * 11 * (-1 : ℤ) ^ r.val * Q1d) : ℤ) := by
        exact_mod_cast hsp1
      push_cast at hc; exact hc
    have hd1 : (((r.val + 1 : ℕ) : ℂ) * ((r.val + 2 : ℕ) : ℂ)) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
    have hd2 : (((r.val + 2 : ℕ) : ℂ) * ((r.val + 3 : ℕ) : ℂ)) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
    have h20 : (20 : ℂ) ^ r.val ≠ 0 := pow_ne_zero r.val (by norm_num)
    have hterm0 :
        (Nat.choose 8 r.val : ℂ) * (((13 / 20 : ℝ) : ℂ)) ^ r.val *
          ((11 : ℂ) * (-1 : ℂ) ^ r.val / (((r.val + 1 : ℕ) : ℂ) * ((r.val + 2 : ℕ) : ℂ))) =
        (p0Num1d r : ℂ) / (Q1d : ℂ) := by
      have h1320 : (((13 / 20 : ℝ) : ℂ)) ^ r.val = (13 : ℂ) ^ r.val / (20 : ℂ) ^ r.val := by
        push_cast; exact div_pow 13 20 r.val
      rw [h1320]; symm; rw [div_eq_iff hQ1d_ne]
      have hmul : (p0Num1d r : ℂ) * ((((r.val + 1 : ℕ) : ℂ) * ((r.val + 2 : ℕ) : ℂ)) * (20 : ℂ) ^ r.val) =
          ((Nat.choose 8 r.val : ℂ) * ((13 : ℂ) ^ r.val / (20 : ℂ) ^ r.val) *
            ((11 : ℂ) * (-1 : ℂ) ^ r.val / (((r.val + 1 : ℕ) : ℂ) * ((r.val + 2 : ℕ) : ℂ))) * (Q1d : ℂ)) *
            ((((r.val + 1 : ℕ) : ℂ) * ((r.val + 2 : ℕ) : ℂ)) * (20 : ℂ) ^ r.val) := by
        calc (p0Num1d r : ℂ) * ((((r.val + 1 : ℕ) : ℂ) * ((r.val + 2 : ℕ) : ℂ)) * (20 : ℂ) ^ r.val)
            = (p0Num1d r : ℂ) * (((r.val + 1 : ℕ) : ℂ) * ((r.val + 2 : ℕ) : ℂ)) * (20 : ℂ) ^ r.val := by ring
          _ = (Nat.choose 8 r.val : ℂ) * (13 : ℂ) ^ r.val * 11 * (-1 : ℂ) ^ r.val * (Q1d : ℂ) := hsp0_c
          _ = (Nat.choose 8 r.val : ℂ) * (((13 : ℂ) ^ r.val / (20 : ℂ) ^ r.val) * (20 : ℂ) ^ r.val) *
              (((11 : ℂ) * (-1 : ℂ) ^ r.val / (((r.val + 1 : ℕ) : ℂ) * ((r.val + 2 : ℕ) : ℂ))) *
                (((r.val + 1 : ℕ) : ℂ) * ((r.val + 2 : ℕ) : ℂ))) * (Q1d : ℂ) := by
              rw [div_mul_cancel₀ _ h20, div_mul_cancel₀ _ hd1]
          _ = _ := by ring
      exact mul_right_cancel₀ (mul_ne_zero hd1 h20) hmul
    have hterm1 :
        -((Nat.choose 8 r.val : ℂ) * (((13 / 20 : ℝ) : ℂ)) ^ r.val *
          ((11 : ℂ) * (-1 : ℂ) ^ r.val / (((r.val + 2 : ℕ) : ℂ) * ((r.val + 3 : ℕ) : ℂ)))) =
        (p1Num1d r : ℂ) / (Q1d : ℂ) := by
      have h1320 : (((13 / 20 : ℝ) : ℂ)) ^ r.val = (13 : ℂ) ^ r.val / (20 : ℂ) ^ r.val := by
        push_cast; exact div_pow 13 20 r.val
      rw [h1320]; symm; rw [div_eq_iff hQ1d_ne]
      have hmul : (p1Num1d r : ℂ) * ((((r.val + 2 : ℕ) : ℂ) * ((r.val + 3 : ℕ) : ℂ)) * (20 : ℂ) ^ r.val) =
          (-((Nat.choose 8 r.val : ℂ) * ((13 : ℂ) ^ r.val / (20 : ℂ) ^ r.val) *
            ((11 : ℂ) * (-1 : ℂ) ^ r.val / (((r.val + 2 : ℕ) : ℂ) * ((r.val + 3 : ℕ) : ℂ)))) * (Q1d : ℂ)) *
            ((((r.val + 2 : ℕ) : ℂ) * ((r.val + 3 : ℕ) : ℂ)) * (20 : ℂ) ^ r.val) := by
        calc (p1Num1d r : ℂ) * ((((r.val + 2 : ℕ) : ℂ) * ((r.val + 3 : ℕ) : ℂ)) * (20 : ℂ) ^ r.val)
            = (p1Num1d r : ℂ) * (((r.val + 2 : ℕ) : ℂ) * ((r.val + 3 : ℕ) : ℂ)) * (20 : ℂ) ^ r.val := by ring
          _ = -((Nat.choose 8 r.val : ℂ) * (13 : ℂ) ^ r.val * 11 * (-1 : ℂ) ^ r.val * (Q1d : ℂ)) := hsp1_c
          _ = -((Nat.choose 8 r.val : ℂ) * (((13 : ℂ) ^ r.val / (20 : ℂ) ^ r.val) * (20 : ℂ) ^ r.val) *
              (((11 : ℂ) * (-1 : ℂ) ^ r.val / (((r.val + 2 : ℕ) : ℂ) * ((r.val + 3 : ℕ) : ℂ))) *
                (((r.val + 2 : ℕ) : ℂ) * ((r.val + 3 : ℕ) : ℂ))) * (Q1d : ℂ)) := by
              rw [div_mul_cancel₀ _ h20, div_mul_cancel₀ _ hd2]
          _ = _ := by ring
      exact mul_right_cancel₀ (mul_ne_zero hd2 h20) hmul
    have hv_fun : v = (fun _ : Fin 1 => v 0) := funext fun i => by fin_cases i; rfl
    have hk_eq : kvarComboPolyVec 11 2 8 (13 / 20) (prependOne v) alpha10 r =
        f_c r + (v 0 - B.center) * f_1 r := by
      unfold kvarComboPolyVec
      rw [hv_fun, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have hf0 : (Fin.last 0 : Fin 1).castSucc = (0 : Fin 2) := rfl
      have hf1 : (Fin.last 1 : Fin 2) = 1 := rfl
      rw [hf0, hf1]
      have hne10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, alpha10, ↓reduceIte, hne10,
        one_mul, zero_mul, add_zero]
      rw [kvarSlotCoeff_11_2]
      have hlin : (Nat.choose 8 r.val : ℂ) * (((13 / 20 : ℝ) : ℂ)) ^ r.val *
            ((11 : ℂ) * (-1 : ℂ) ^ r.val / (((r.val + 1 : ℕ) : ℂ) * ((r.val + 2 : ℕ) : ℂ)) -
             v 0 * ((11 : ℂ) * (-1 : ℂ) ^ r.val / (((r.val + 2 : ℕ) : ℂ) * ((r.val + 3 : ℕ) : ℂ)))) =
          ((p0Num1d r : ℂ) / (Q1d : ℂ)) + v 0 * ((p1Num1d r : ℂ) / (Q1d : ℂ)) := by
        rw [← hterm0, ← hterm1]; ring
      rw [hlin]
      have hp0_ofR : (p0Num1d r : ℂ) / (Q1d : ℂ) = (((p0Num1d r : ℝ) / (Q1d : ℝ)) : ℂ) := by
        rw [Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_intCast]
      have hp1_ofR : (p1Num1d r : ℂ) / (Q1d : ℂ) = (((p1Num1d r : ℝ) / (Q1d : ℝ)) : ℂ) := by
        rw [Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_intCast]
      have hf1_eq : f_1 r = (p1Num1d r : ℂ) / (Q1d : ℂ) := by
        rw [hp1_ofR]; apply Complex.ext <;> simp [f_1]
      have hfc_eq : f_c r = ((p0Num1d r : ℂ) / (Q1d : ℂ)) + B.center * ((p1Num1d r : ℂ) / (Q1d : ℂ)) := by
        rw [hcenter, hp0_ofR, hp1_ofR]
        apply Complex.ext
        · simp only [f_c, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            mul_zero, sub_zero, Int.cast_add, Int.cast_mul, div_mul_div_comm]
          rw [add_div, mul_div_mul_right _ _ hvcDen_r_ne, mul_comm (Q1d : ℝ) (vcDen : ℝ)]
        · simp only [f_c, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            mul_zero, zero_add, add_zero, Int.cast_mul, div_mul_div_comm]
          rw [mul_comm (Q1d : ℝ) (vcDen : ℝ)]
      rw [hfc_eq, hf1_eq]; ring
    rw [hk_eq]; ring
  have hδ_le : ‖v 0 - B.center‖ ≤ radHi := by
    have h1 := PolarBox.mem_norm_sub_center_le hB (hv 0)
    have hrad_le : B.radius ≤ radHi := by
      have hsq : B.radius ^ 2 ≤ radHi ^ 2 := by
        rw [PolarBox.radius, Real.sq_sqrt (PolarBox.radiusSq_nonneg hB)]
        exact hradSq
      exact le_of_sq_le_sq_nonneg (PolarBox.radius_nonneg B) hrad hsq
    exact le_trans h1 hrad_le
  intro ζ hζ
  rw [hpoly_eq ζ]
  exact cert_disk_gt_one_linear
    (D := 10000) (Dmu := 200) (C2D := 10000) (Qfc := Q1d * vcDen) (Qp1 := Q1d)
    (c1Scaled := c1Scaled) (c2Num := c2Num) (m := 101 / 100) (γ := γ) (radHi := radHi)
    (by norm_num) (by norm_num) (by norm_num)
    (by rw [Int.cast_mul]; exact mul_pos hQ1d_pos hvcDen) hQ1d_pos
    (by norm_num) hγ hrad hmargin hc1 hc2
    (fun r => p0Num1d r * vcDen + vcReNum * p1Num1d r) (fun r => vcImNum * p1Num1d r)
    p1Num1d (fun _ => 0) pInt p1Int1d sInt mus
    hchk herr p1Int1d_err_ok f_c f_1 (fun _ => rfl) (fun _ => rfl)
    (v 0 - B.center) hδ_le ζ hζ

private lemma rotQ_zero : rotQ 0 = 1 := rfl
private lemma rotQ_one : rotQ 1 = Complex.I := rfl

/-! #### The 6 Stage-1d Pure-Integer Certificates (`q0_0..q0_4`, `q1_0`) -/

-- Leaf `q0_0`: q = 0, r ∈ [699/1000, 1], t ∈ [0, 1/4]
private def q0_0_pInt : Fin 9 → ZC
  | ⟨0, _⟩ => (39905, -3834) | ⟨1, _⟩ => (-56086, 9967) | ⟨2, _⟩ => (54870, -13606)
  | ⟨3, _⟩ => (-38155, 11792) | ⟨4, _⟩ => (18871, -6843) | ⟨5, _⟩ => (-6509, 2669)
  | ⟨6, _⟩ => (1492, -675) | ⟨7, _⟩ => (-205, 100) | ⟨8, _⟩ => (13, -7)
private def q0_0_mus : Fin 8 → ZC
  | ⟨0, _⟩ => (41, 32) | ⟨1, _⟩ => (42, 63) | ⟨2, _⟩ => (13, 126) | ⟨3, _⟩ => (61, 13)
  | ⟨4, _⟩ => (42, -23) | ⟨5, _⟩ => (52, -31) | ⟨6, _⟩ => (36, -70) | ⟨7, _⟩ => (-4, -133)
private def q0_0_sInt : Fin 9 → ZC
  | ⟨0, _⟩ => (10, 11) | ⟨1, _⟩ => (-148, -157) | ⟨2, _⟩ => (1018, 1035)
  | ⟨3, _⟩ => (-4153, -3969) | ⟨4, _⟩ => (11183, 9731) | ⟨5, _⟩ => (-21010, -15574)
  | ⟨6, _⟩ => (28837, 15575) | ⟨7, _⟩ => (-30949, -7957) | ⟨8, _⟩ => (20441, 0)

private lemma stage1d_q0_0_closed :
    BoxNodeClosed (show (1 + 1) + 8 = 10 by omega)
      (fun _ : Fin 1 => ⟨0, 699 / 1000, 1, 0, 1 / 4⟩) (13 / 20 : ℝ) 0 true false := by
  refine stage1d_leaf_of_int_cert
    (hB := ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (vcReNum := 107037) (vcImNum := 27184) (vcDen := 130000) (hvcDen := by norm_num)
    (hcenter := by
      apply Complex.ext <;>
        (simp only [PolarBox.center, rotQ_zero, stereoUnit, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]; norm_num))
    (radHi := 1369 / 5000) (γ := 3 / 20) (hrad := by norm_num) (hγ := by norm_num)
    (hradSq := by unfold PolarBox.radiusSq; norm_num)
    (c1Scaled := 1173115000000) (c2Num := 5748)
    (by norm_num) (by norm_num) (by norm_num)
    q0_0_pInt q0_0_sInt q0_0_mus (by decide) (by decide)

-- Leaf `q0_1`: q = 0, r ∈ [699/1000, 1], t ∈ [1/4, 1/2]
private def q0_1_pInt : Fin 9 → ZC
  | ⟨0, _⟩ => (43266, -10241) | ⟨1, _⟩ => (-64825, 26625) | ⟨2, _⟩ => (66798, -36344)
  | ⟨3, _⟩ => (-48493, 31498) | ⟨4, _⟩ => (24871, -18280) | ⟨5, _⟩ => (-8849, 7129)
  | ⟨6, _⟩ => (2083, -1802) | ⟨7, _⟩ => (-292, 268) | ⟨8, _⟩ => (19, -18)
private def q0_1_mus : Fin 8 → ZC
  | ⟨0, _⟩ => (46, 23) | ⟨1, _⟩ => (58, 21) | ⟨2, _⟩ => (45, -34) | ⟨3, _⟩ => (59, -22)
  | ⟨4, _⟩ => (45, 64) | ⟨5, _⟩ => (22, 129) | ⟨6, _⟩ => (41, -75) | ⟨7, _⟩ => (-4, -154)
private def q0_1_sInt : Fin 9 → ZC
  | ⟨0, _⟩ => (29, 19) | ⟨1, _⟩ => (-421, -283) | ⟨2, _⟩ => (2849, 1857)
  | ⟨3, _⟩ => (-11364, -7118) | ⟨4, _⟩ => (29600, 17421) | ⟨5, _⟩ => (-52671, -27846)
  | ⟨6, _⟩ => (65241, 27967) | ⟨7, _⟩ => (-56794, -14687) | ⟨8, _⟩ => (30380, 0)

private lemma stage1d_q0_1_closed :
    BoxNodeClosed (show (1 + 1) + 8 = 10 by omega)
      (fun _ : Fin 1 => ⟨0, 699 / 1000, 1, 1 / 4, 1 / 2⟩) (13 / 20 : ℝ) 0 true false := by
  refine stage1d_leaf_of_int_cert
    (hB := ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (vcReNum := 93445) (vcImNum := 81552) (vcDen := 146000) (hvcDen := by norm_num)
    (hcenter := by
      apply Complex.ext <;>
        (simp only [PolarBox.center, rotQ_zero, stereoUnit, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]; norm_num))
    (radHi := 1289 / 5000) (γ := 2 / 5) (hrad := by norm_num) (hγ := by norm_num)
    (hradSq := by unfold PolarBox.radiusSq; norm_num)
    (c1Scaled := 1428140000000) (c2Num := 2327)
    (by norm_num) (by norm_num) (by norm_num)
    q0_1_pInt q0_1_sInt q0_1_mus (by decide) (by decide)

-- Leaf `q0_2`: q = 0, r ∈ [699/1000, 1], t ∈ [1/2, 5/8]
private def q0_2_pInt : Fin 9 → ZC
  | ⟨0, _⟩ => (46913, -13310) | ⟨1, _⟩ => (-74306, 34605) | ⟨2, _⟩ => (79739, -47236)
  | ⟨3, _⟩ => (-59709, 40938) | ⟨4, _⟩ => (31380, -23759) | ⟨5, _⟩ => (-11387, 9266)
  | ⟨6, _⟩ => (2725, -2342) | ⟨7, _⟩ => (-388, 348) | ⟨8, _⟩ => (25, -23)
private def q0_2_mus : Fin 8 → ZC
  | ⟨0, _⟩ => (51, 8) | ⟨1, _⟩ => (54, 31) | ⟨2, _⟩ => (47, 64) | ⟨3, _⟩ => (25, 131)
  | ⟨4, _⟩ => (57, -13) | ⟨5, _⟩ => (50, -39) | ⟨6, _⟩ => (43, -75) | ⟨7, _⟩ => (5, -161)
private def q0_2_sInt : Fin 9 → ZC
  | ⟨0, _⟩ => (37, 20) | ⟨1, _⟩ => (-558, -301) | ⟨2, _⟩ => (3769, 1996)
  | ⟨3, _⟩ => (-15020, -7718) | ⟨4, _⟩ => (39023, 19081) | ⟨5, _⟩ => (-68988, -30882)
  | ⟨6, _⟩ => (84155, 31518) | ⟨7, _⟩ => (-70687, -16934) | ⟨8, _⟩ => (37235, 0)

private lemma stage1d_q0_2_closed :
    BoxNodeClosed (show (1 + 1) + 8 = 10 by omega)
      (fun _ : Fin 1 => ⟨0, 699 / 1000, 1, 1 / 2, 5 / 8⟩) (13 / 20 : ℝ) 0 true false := by
  refine stage1d_leaf_of_int_cert
    (hB := ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (vcReNum := 297325) (vcImNum := 489312) (vcDen := 674000) (hvcDen := by norm_num)
    (hcenter := by
      apply Complex.ext <;>
        (simp only [PolarBox.center, rotQ_zero, stereoUnit, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]; norm_num))
    (radHi := 1753 / 10000) (γ := 11 / 50) (hrad := by norm_num) (hγ := by norm_num)
    (hradSq := by unfold PolarBox.radiusSq; norm_num)
    (c1Scaled := 1244522000000) (c2Num := 1705)
    (by norm_num) (by norm_num) (by norm_num)
    q0_2_pInt q0_2_sInt q0_2_mus (by decide) (by decide)

-- Leaf `q0_3`: q = 0, r ∈ [699/1000, 1], t ∈ [5/8, 3/4]
private def q0_3_pInt : Fin 9 → ZC
  | ⟨0, _⟩ => (49423, -14541) | ⟨1, _⟩ => (-80833, 37808) | ⟨2, _⟩ => (88649, -51607)
  | ⟨3, _⟩ => (-67431, 44726) | ⟨4, _⟩ => (35861, -25957) | ⟨5, _⟩ => (-13135, 10123)
  | ⟨6, _⟩ => (3167, -2559) | ⟨7, _⟩ => (-453, 380) | ⟨8, _⟩ => (29, -25)
private def q0_3_mus : Fin 8 → ZC
  | ⟨0, _⟩ => (51, 4) | ⟨1, _⟩ => (56, 33) | ⟨2, _⟩ => (47, 65) | ⟨3, _⟩ => (57, -9)
  | ⟨4, _⟩ => (27, 133) | ⟨5, _⟩ => (52, -39) | ⟨6, _⟩ => (44, -75) | ⟨7, _⟩ => (10, -163)
private def q0_3_sInt : Fin 9 → ZC
  | ⟨0, _⟩ => (42, 20) | ⟨1, _⟩ => (-640, -305) | ⟨2, _⟩ => (4324, 2030)
  | ⟨3, _⟩ => (-17185, -7877) | ⟨4, _⟩ => (44476, 19554) | ⟨5, _⟩ => (-78167, -31788)
  | ⟨6, _⟩ => (94416, 32602) | ⟨7, _⟩ => (-77899, -17612) | ⟨8, _⟩ => (40233, 0)

private lemma stage1d_q0_3_closed :
    BoxNodeClosed (show (1 + 1) + 8 = 10 by omega)
      (fun _ : Fin 1 => ⟨0, 699 / 1000, 1, 5 / 8, 3 / 4⟩) (13 / 20 : ℝ) 0 true false := by
  refine stage1d_leaf_of_int_cert
    (hB := ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (vcReNum := 229365) (vcImNum := 598048) (vcDen := 754000) (hvcDen := by norm_num)
    (hcenter := by
      apply Complex.ext <;>
        (simp only [PolarBox.center, rotQ_zero, stereoUnit, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]; norm_num))
    (radHi := 1707 / 10000) (γ := 1 / 5) (hrad := by norm_num) (hγ := by norm_num)
    (hradSq := by unfold PolarBox.radiusSq; norm_num)
    (c1Scaled := 1224120000000) (c2Num := 1749)
    (by norm_num) (by norm_num) (by norm_num)
    q0_3_pInt q0_3_sInt q0_3_mus (by decide) (by decide)

-- Leaf `q0_4`: q = 0, r ∈ [699/1000, 1], t ∈ [3/4, 1]
private def q0_4_pInt : Fin 9 → ZC
  | ⟨0, _⟩ => (52933, -15436) | ⟨1, _⟩ => (-89958, 40134) | ⟨2, _⟩ => (101105, -54784)
  | ⟨3, _⟩ => (-78226, 47479) | ⟨4, _⟩ => (42126, -27555) | ⟨5, _⟩ => (-15578, 10746)
  | ⟨6, _⟩ => (3784, -2716) | ⟨7, _⟩ => (-545, 404) | ⟨8, _⟩ => (35, -27)
private def q0_4_mus : Fin 8 → ZC
  | ⟨0, _⟩ => (51, -9) | ⟨1, _⟩ => (59, 3) | ⟨2, _⟩ => (53, 35) | ⟨3, _⟩ => (48, 64)
  | ⟨4, _⟩ => (28, 135) | ⟨5, _⟩ => (54, -39) | ⟨6, _⟩ => (45, -75) | ⟨7, _⟩ => (15, -163)
private def q0_4_sInt : Fin 9 → ZC
  | ⟨0, _⟩ => (49, 20) | ⟨1, _⟩ => (-742, -302) | ⟨2, _⟩ => (4997, 2011)
  | ⟨3, _⟩ => (-19793, -7834) | ⟨4, _⟩ => (50984, 19534) | ⟨5, _⟩ => (-88981, -31902)
  | ⟨6, _⟩ => (106317, 32866) | ⟨7, _⟩ => (-86109, -17821) | ⟨8, _⟩ => (43427, 0)

private lemma stage1d_q0_4_closed :
    BoxNodeClosed (show (1 + 1) + 8 = 10 by omega)
      (fun _ : Fin 1 => ⟨0, 699 / 1000, 1, 3 / 4, 1⟩) (13 / 20 : ℝ) 0 true false := by
  refine stage1d_leaf_of_int_cert
    (hB := ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (vcReNum := 25485) (vcImNum := 190288) (vcDen := 226000) (hvcDen := by norm_num)
    (hcenter := by
      apply Complex.ext <;>
        (simp only [PolarBox.center, rotQ_zero, stereoUnit, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]; norm_num))
    (radHi := 2047 / 10000) (γ := 21 / 100) (hrad := by norm_num) (hγ := by norm_num)
    (hradSq := by unfold PolarBox.radiusSq; norm_num)
    (c1Scaled := 1234321000000) (c2Num := 2415)
    (by norm_num) (by norm_num) (by norm_num)
    q0_4_pInt q0_4_sInt q0_4_mus (by decide) (by decide)

-- Leaf `q1_0`: q = 1, r ∈ [699/1000, 1], t ∈ [0, 1]
private def q1_0_pInt : Fin 9 → ZC
  | ⟨0, _⟩ => (67459, -9344) | ⟨1, _⟩ => (-127728, 24296) | ⟨2, _⟩ => (152660, -33164)
  | ⟨3, _⟩ => (-122907, 28742) | ⟨4, _⟩ => (68057, -16681) | ⟨5, _⟩ => (-25691, 6505)
  | ⟨6, _⟩ => (6341, -1644) | ⟨7, _⟩ => (-925, 244) | ⟨8, _⟩ => (61, -16)
private def q1_0_mus : Fin 8 → ZC
  | ⟨0, _⟩ => (53, -35) | ⟨1, _⟩ => (60, -16) | ⟨2, _⟩ => (53, 16) | ⟨3, _⟩ => (56, 31)
  | ⟨4, _⟩ => (50, 69) | ⟨5, _⟩ => (31, 143) | ⟨6, _⟩ => (49, -72) | ⟨7, _⟩ => (29, -155)
private def q1_0_sInt : Fin 9 → ZC
  | ⟨0, _⟩ => (69, 11) | ⟨1, _⟩ => (-1023, -175) | ⟨2, _⟩ => (6780, 1200)
  | ⟨3, _⟩ => (-26349, -4804) | ⟨4, _⟩ => (66230, 12301) | ⟨5, _⟩ => (-111918, -20575)
  | ⟨6, _⟩ => (128108, 21555) | ⟨7, _⟩ => (-98266, -11681) | ⟨8, _⟩ => (46326, 0)

private lemma stage1d_q1_0_closed :
    BoxNodeClosed (show (1 + 1) + 8 = 10 by omega)
      (fun _ : Fin 1 => ⟨1, 699 / 1000, 1, 0, 1⟩) (13 / 20 : ℝ) 0 true false := by
  refine stage1d_leaf_of_int_cert
    (hB := ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (vcReNum := -6796) (vcImNum := 5097) (vcDen := 10000) (hvcDen := by norm_num)
    (hcenter := by
      apply Complex.ext <;>
        (simp only [PolarBox.center, rotQ_one, stereoUnit, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; norm_num))
    (radHi := 8381 / 10000) (γ := 16 / 25) (hrad := by norm_num) (hγ := by norm_num)
    (hradSq := by unfold PolarBox.radiusSq; norm_num)
    (c1Scaled := 1672964000000) (c2Num := 18000)
    (by norm_num) (by norm_num) (by norm_num)
    q1_0_pInt q1_0_sInt q1_0_mus (by decide) (by decide)

private lemma updateBox_k1 (B B' : PolarBox) :
    updateBox (fun _ : Fin 1 => B) 0 B' = fun _ : Fin 1 => B' := by
  funext i; fin_cases i; simp [updateBox]

/-- **STAGE 1d QUADRANT-0 PURE-KERNEL THEOREM** (replays all 4 `of_splitT` splits + 5 GWS leaves
    of `stage1d_q0.bin` completely inside Lean 4's pure kernel!). -/
theorem stage1d_q0_closed :
    BoxNodeClosed (show (1 + 1) + 8 = 10 by omega)
      (fun _ : Fin 1 => PolarBox.fullQuad 0 R1b 1) R1d 0 true false := by
  apply boxNodeClosed_mono_R (by unfold R1d r1dI scaleI; norm_num : R1d ≤ 13 / 20)
  apply boxNodeClosed_subbox_k1 (B' := ⟨0, 699 / 1000, 1, 0, 1⟩)
    rfl (by unfold PolarBox.fullQuad R1b r1bI scaleI; norm_num) le_rfl le_rfl le_rfl
  apply BoxNodeClosed.of_splitT 0 (1 / 2)
  · rw [updateBox_k1]
    apply BoxNodeClosed.of_splitT 0 (1 / 4)
    · rw [updateBox_k1]; exact stage1d_q0_0_closed
    · rw [updateBox_k1]; exact stage1d_q0_1_closed
  · rw [updateBox_k1]
    apply BoxNodeClosed.of_splitT 0 (3 / 4)
    · rw [updateBox_k1]
      apply BoxNodeClosed.of_splitT 0 (5 / 8)
      · rw [updateBox_k1]; exact stage1d_q0_2_closed
      · rw [updateBox_k1]; exact stage1d_q0_3_closed
    · rw [updateBox_k1]; exact stage1d_q0_4_closed

/-- **STAGE 1d QUADRANT-1 PURE-KERNEL THEOREM** (discharges `stage1d_q1.bin` in 1 GWS leaf
    completely inside Lean 4's pure kernel!). -/
theorem stage1d_q1_closed :
    BoxNodeClosed (show (1 + 1) + 8 = 10 by omega)
      (fun _ : Fin 1 => PolarBox.fullQuad 1 R1b 1) R1d 0 true false := by
  apply boxNodeClosed_mono_R (by unfold R1d r1dI scaleI; norm_num : R1d ≤ 13 / 20)
  apply boxNodeClosed_subbox_k1 (B' := ⟨1, 699 / 1000, 1, 0, 1⟩)
    rfl (by unfold PolarBox.fullQuad R1b r1bI scaleI; norm_num) le_rfl le_rfl le_rfl
  exact stage1d_q1_0_closed

/-! ### Part 8: Exact Reduction of `hQ0` & `hQ1` to the 2,048 Task Roots -/

private lemma grid4End_mono (lo hi : ℕ) {i j : ℕ} (hij : i ≤ j) :
    grid4End lo hi i ≤ grid4End lo hi j := by
  unfold grid4End
  exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_left (hi - lo) hij)) lo

private lemma grid4_interval_cover {lo hi : ℕ} (hle : lo ≤ hi) {x : ℝ}
    (hxlo : (lo : ℝ) / (scaleI : ℝ) ≤ x) (hxhi : x ≤ (hi : ℝ) / (scaleI : ℝ)) :
    ∃ i : Fin 4,
      (grid4End lo hi i.val : ℝ) / (scaleI : ℝ) ≤ x ∧
      x ≤ (grid4End lo hi (i.val + 1) : ℝ) / (scaleI : ℝ) := by
  have h0 : grid4End lo hi 0 = lo := by unfold grid4End; omega
  have h4 : grid4End lo hi 4 = hi := by unfold grid4End; omega
  rcases le_total x ((grid4End lo hi 2 : ℝ) / (scaleI : ℝ)) with hle2 | hge2
  · rcases le_total x ((grid4End lo hi 1 : ℝ) / (scaleI : ℝ)) with hle1 | hge1
    · exact ⟨0, by rwa [h0], hle1⟩
    · exact ⟨1, hge1, hle2⟩
  · rcases le_total x ((grid4End lo hi 3 : ℝ) / (scaleI : ℝ)) with hle3 | hge3
    · exact ⟨2, hge2, hle3⟩
    · exact ⟨3, hge3, by rwa [h4]⟩

private lemma polarBoxOfDyadic_grid4_cover {q : Fin 4} {rLo rHi : ℕ} (hr : rLo ≤ rHi)
    {w : ℂ} (hw : (polarBoxOfDyadic q rLo rHi 0 scaleI).mem w) :
    ∃ (ir it : Fin 4),
      (polarBoxOfDyadic q (grid4End rLo rHi ir.val) (grid4End rLo rHi (ir.val + 1))
        (grid4End 0 scaleI it.val) (grid4End 0 scaleI (it.val + 1))).mem w := by
  rcases hw with ⟨r, t, hrlo, hrhi, htlo, hthi, rfl⟩
  rcases grid4_interval_cover hr hrlo hrhi with ⟨ir, hir1, hir2⟩
  rcases grid4_interval_cover (Nat.zero_le scaleI) htlo hthi with ⟨it, hit1, hit2⟩
  exact ⟨ir, it, r, t, hir1, hir2, hit1, hit2, rfl⟩

private lemma fullQuad_eq_polarBoxOfDyadic (q : Fin 4) (rLo : ℕ) :
    PolarBox.fullQuad q ((rLo : ℝ) / (scaleI : ℝ)) 1 =
      polarBoxOfDyadic q rLo scaleI 0 scaleI := by
  unfold PolarBox.fullQuad polarBoxOfDyadic scaleI
  congr 1 <;> norm_num

private lemma stage1d_quad_of_tasks (q1 : Fin 4) (hq1 : q1.val < 2)
    (hStage1d : BoxNodeClosed (show (1 + 1) + 8 = 10 by omega)
      (fun _ : Fin 1 => PolarBox.fullQuad q1 R1b 1) R1d 0 true false)
    (hTasks : ∀ tid : Fin 2048, (tid.val / 1024) % 2 = q1.val →
      BoxNodeClosed (show (2 + 1) + 7 = 10 by omega)
        (taskBoxes tid) (taskBox2 tid).rHi 0 true false) :
    BoxNodeClosed (show (1 + 1) + 8 = 10 by omega)
      (fun _ : Fin 1 => PolarBox.fullQuad q1 R1b 1) 1 0 true false := by
  apply BoxNodeClosed.of_rcut_drop (rCut := R1d) (fun hf => absurd hf (by decide)) hStage1d
  intro q2 v z hv hz hord htail hout hw1
  -- Unpack `v 0 ∈ fullQuad q1 R1b 1` and `v 1 ∈ fullQuad q2 R1d 1`
  have hv0_mem : (polarBoxOfDyadic q1 r1bI scaleI 0 scaleI).mem (v 0) := by
    have h := hv 0
    simp only [snocVec, Fin.val_zero, Nat.zero_lt_one, ↓reduceDIte] at h
    rwa [← fullQuad_eq_polarBoxOfDyadic q1 r1bI]
  rcases polarBoxOfDyadic_grid4_cover (by unfold r1bI scaleI; omega) hv0_mem with ⟨ir1, it1, hb1⟩
  set r1Hi : ℕ := grid4End r1bI scaleI (ir1.val + 1)
  have hr1_le : r1dI ≤ r1Hi := by
    unfold r1Hi grid4End r1bI r1dI scaleI; omega
  have hr1_valid : (polarBoxOfDyadic q1 (grid4End r1bI scaleI ir1.val) r1Hi
      (grid4End 0 scaleI it1.val) (grid4End 0 scaleI (it1.val + 1))).Valid := by
    have hS : (0 : ℝ) < (scaleI : ℝ) := by unfold scaleI; norm_num
    refine ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hS),
      div_le_div_of_nonneg_right (by exact_mod_cast (by unfold r1Hi grid4End r1bI scaleI; omega)) (le_of_lt hS),
      div_nonneg (Nat.cast_nonneg _) (le_of_lt hS),
      div_le_div_of_nonneg_right (by exact_mod_cast (by unfold grid4End scaleI; omega)) (le_of_lt hS),
      (div_le_one hS).mpr (by exact_mod_cast (by unfold grid4End scaleI; omega))⟩
  -- Clip `v 1` radius to `r1Hi / scaleI` using `‖v 1‖ ≤ ‖v 0‖ ≤ r1Hi / scaleI`
  have hv1_mem : (polarBoxOfDyadic q2 r1dI r1Hi 0 scaleI).mem (v 1) := by
    have h1 := hv 1
    simp only [snocVec, Fin.val_one, lt_irrefl, ↓reduceDIte] at h1
    rcases h1 with ⟨r, t, hrlo, _, htlo, hthi, hv1_eq⟩
    have hnorm0 : ‖v 0‖ ≤ (r1Hi : ℝ) / (scaleI : ℝ) := (PolarBox.mem_norm_bounds hr1_valid hb1).2
    have hnorm1 : ‖v 1‖ ≤ ‖v 0‖ := hord 0 1 le_rfl (by decide)
    have hr0 : 0 ≤ r := le_trans (by unfold R1d r1dI scaleI; positivity) hrlo
    have hreq : ‖v 1‖ = r := by
      rw [hv1_eq, norm_mul, norm_mul, norm_rotQ, norm_stereoUnit, mul_one, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hr0]
    have ht1 : t ≤ (scaleI : ℝ) / (scaleI : ℝ) := by
      have hS_ne : (scaleI : ℝ) ≠ 0 := by unfold scaleI; norm_num
      rwa [div_self hS_ne]
    exact ⟨r, t, hrlo, by linarith, by simpa [polarBoxOfDyadic] using htlo, ht1, hv1_eq⟩
  rcases polarBoxOfDyadic_grid4_cover hr1_le hv1_mem with ⟨ir2, it2, hb2⟩
  -- Construct the exact `tid : Fin 2048` matching `(q1, ir1, it1, q2, ir2, it2)`
  set tid : Fin 2048 :=
    ⟨((((q1.val * 4 + ir1.val) * 4 + it1.val) * 4 + q2.val) * 4 + ir2.val) * 4 + it2.val, by omega⟩
  have htid_q1 : (tid.val / 1024) % 2 = q1.val := by dsimp only [tid]; omega
  have htid_ir1 : (tid.val / 256) % 4 = ir1.val := by dsimp only [tid]; omega
  have htid_it1 : (tid.val / 64) % 4 = it1.val := by dsimp only [tid]; omega
  have htid_q2 : (tid.val / 16) % 4 = q2.val := by dsimp only [tid]; omega
  have htid_ir2 : (tid.val / 4) % 4 = ir2.val := by dsimp only [tid]; omega
  have htid_it2 : tid.val % 4 = it2.val := by dsimp only [tid]; omega
  have hbox1_eq : taskBox1 tid =
      polarBoxOfDyadic q1 (grid4End r1bI scaleI ir1.val) (grid4End r1bI scaleI (ir1.val + 1))
        (grid4End 0 scaleI it1.val) (grid4End 0 scaleI (it1.val + 1)) := by
    unfold taskBox1
    have hqf : (⟨(tid.val / 1024) % 2, by omega⟩ : Fin 4) = q1 := Fin.ext htid_q1
    rw [hqf, htid_ir1, htid_it1]
  have hbox2_eq : taskBox2 tid =
      polarBoxOfDyadic q2 (grid4End r1dI r1Hi ir2.val) (grid4End r1dI r1Hi (ir2.val + 1))
        (grid4End 0 scaleI it2.val) (grid4End 0 scaleI (it2.val + 1)) := by
    unfold taskBox2
    have hqf : (⟨(tid.val / 16) % 4, by omega⟩ : Fin 4) = q2 := Fin.ext htid_q2
    simp only [htid_ir1, htid_ir2, htid_it2, hqf]; rfl
  have hb2_valid : (taskBox2 tid).Valid := by
    rw [hbox2_eq]
    have hS : (0 : ℝ) < (scaleI : ℝ) := by unfold scaleI; norm_num
    refine ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hS),
      div_le_div_of_nonneg_right (by exact_mod_cast grid4End_mono r1dI r1Hi (Nat.le_succ ir2.val)) (le_of_lt hS),
      div_nonneg (Nat.cast_nonneg _) (le_of_lt hS),
      div_le_div_of_nonneg_right (by exact_mod_cast grid4End_mono 0 scaleI (Nat.le_succ it2.val)) (le_of_lt hS),
      (div_le_one hS).mpr (by exact_mod_cast (by unfold grid4End scaleI; omega))⟩
  apply hTasks tid htid_q1 v z
  · intro i; fin_cases i
    · simpa [taskBoxes, hbox1_eq] using hb1
    · simpa [taskBoxes, hbox2_eq] using hb2
  · intro t
    have hzt : ‖z t‖ ≤ ‖v 1‖ := htail 1 t (by omega)
    have hv1_hi : ‖v 1‖ ≤ (taskBox2 tid).rHi :=
      (PolarBox.mem_norm_bounds hb2_valid (by rwa [hbox2_eq])).2
    exact le_trans hzt hv1_hi
  · exact hord
  · exact htail
  · exact hout
  · exact hw1

/-- **STAGE 1d QUADRANT-0 REDUCTION TO TASKS `0..1023`**:
    Discharges `stage1d_q0.bin` in Lean 4's pure kernel and reduces `hQ0` to tasks `tid < 1024`. -/
theorem stage1d_q0_of_tasks
    (hTasks : ∀ tid : Fin 2048, tid.val < 1024 →
      BoxNodeClosed (show (2 + 1) + 7 = 10 by omega)
        (taskBoxes tid) (taskBox2 tid).rHi 0 true false) :
    BoxNodeClosed (show (1 + 1) + 8 = 10 by omega)
      (fun _ : Fin 1 => PolarBox.fullQuad 0 R1b 1) 1 0 true false :=
  stage1d_quad_of_tasks 0 (by omega) stage1d_q0_closed (fun tid hq => hTasks tid (by omega))

/-- **STAGE 1d QUADRANT-1 REDUCTION TO TASKS `1024..2047`**:
    Discharges `stage1d_q1.bin` in Lean 4's pure kernel and reduces `hQ1` to tasks `1024 ≤ tid`. -/
theorem stage1d_q1_of_tasks
    (hTasks : ∀ tid : Fin 2048, 1024 ≤ tid.val →
      BoxNodeClosed (show (2 + 1) + 7 = 10 by omega)
        (taskBoxes tid) (taskBox2 tid).rHi 0 true false) :
    BoxNodeClosed (show (1 + 1) + 8 = 10 by omega)
      (fun _ : Fin 1 => PolarBox.fullQuad 1 R1b 1) 1 0 true false :=
  stage1d_quad_of_tasks 1 (by omega) stage1d_q1_closed (fun tid hq => hTasks tid (by omega))

/-- **UPGRADED END-TO-END DEGREE-11 MASTER THEOREM (`dual_smale_11_of_2048_tasks`)**:
    Completely discharges Stage 0 (`δ = 1/5`), Stage 1b (`stage1b.bin`, 1 leaf),
    Stage 1d Quadrant 0 (`stage1d_q0.bin`, 4 splits + 5 leaves), AND Stage 1d Quadrant 1
    (`stage1d_q1.bin`, 1 leaf) inside Lean 4.36.0's pure kernel — leaving ONLY the exact
    2,048 two-variable Ordering B task boxes (`tasks/tid_0000.bin .. tasks/tid_2047.bin`)
    as hypotheses! -/
theorem dual_smale_11_of_2048_tasks
    (hTasks : ∀ tid : Fin 2048,
      BoxNodeClosed (show (2 + 1) + 7 = 10 by omega)
        (taskBoxes tid) (taskBox2 tid).rHi 0 true false)
    (P : ℂ[X]) (hdeg : P.natDegree = 11) (hP0 : P.eval 0 = 0) (hP'0 : (derivative P).eval 0 = 1) :
    (∃ ζ : ℂ, (derivative P).eval ζ = 0 ∧ (1 : ℝ) / 11 < ‖P.eval ζ / ζ‖) ∨
      (∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, P.eval z = (1 - (1 - c * z) ^ 11) / (11 * c)) :=
  dual_smale_11_of_orderingB_polarCover (R1b := R1b)
    stage1b_closed
    (stage1d_q0_of_tasks (fun tid _ => hTasks tid))
    (stage1d_q1_of_tasks (fun tid _ => hTasks tid))
    P hdeg hP0 hP'0

end DualSmale11
