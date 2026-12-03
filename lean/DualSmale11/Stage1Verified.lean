/-
  DualSmale11/Stage1Verified.lean

  Pure-kernel Lean 4.36.0 verification of ALL Stage-1 certificates (`stage1b.bin`, `stage1d_q0.bin`,
  `stage1d_q1.bin` — all 7 leaves and 4 angular splits) and exact reduction of `hQ0` and `hQ1`
  to the 2,048 two-variable Ordering B task roots (`tasks/tid_0000.bin .. tasks/tid_2047.bin`).

  Zero `sorry`, zero `admit`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.

  Performance architecture:
    - All kernel-decided certificate checks operate strictly on ground-literal `List ZC` (`List (ℤ × ℤ)`)
      and `List ℤ` with constructor-matched `intAbs`, ground-literal step-by-step witness chains
      (`checkExpandChain`), and precomputed `dmuPow = Dmu ^ d` — guaranteeing depth-1 call-by-name
      kernel reduction with ZERO `Fin`, ZERO `omega`, ZERO `dite`, and ZERO recursive thunk blowup.
    - `stage1b_closed`: unconditionally discharges `hStage1b` at `R1b = 734,003 / 2^20`.
    - `stage1d_q0_closed` (4 `of_splitT` splits + 5 leaves) and `stage1d_q1_closed` (1 leaf):
      unconditionally discharge both Stage-1d upper-half annulus quadrants at `R1d = 681,574 / 2^20`.
    - `stage1d_q0_of_tasks`, `stage1d_q1_of_tasks`, and `dual_smale_11_of_2048_tasks`:
      reduce the entire Degree-11 Dual Smale Conjecture solely to the 2,048 exact two-variable task roots.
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

/-- Pure-integer complex pair `(re, im) : ℤ × ℤ`. -/
abbrev ZC := ℤ × ℤ

/-- Constructor-matched `intAbs` (evaluates its argument strictly ONCE in call-by-name kernel `whnf`). -/
def intAbs : ℤ → ℤ
  | Int.ofNat n => Int.ofNat n
  | Int.negSucc n => Int.ofNat (n + 1)

private lemma intAbs_eq_if (x : ℤ) : intAbs x = if x < 0 then -x else x := by
  cases x with
  | ofNat n =>
    have h : ¬ (Int.ofNat n < 0) := by omega
    simp [intAbs, h]
  | negSucc n =>
    have h : Int.negSucc n < 0 := by omega
    have hneg : -Int.negSucc n = Int.ofNat (n + 1) := by omega
    simp [intAbs, h, hneg]

private lemma intAbs_cast (x : ℤ) : ((intAbs x : ℤ) : ℝ) = |(x : ℝ)| := by
  rw [intAbs_eq_if]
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

def allList {α : Type*} (f : α → Bool) : List α → Bool
  | [] => true
  | a :: as => f a && allList f as

def listGetD {α : Type*} (d : α) : List α → ℕ → α
  | [], _ => d
  | a :: _, 0 => a
  | _ :: as, n + 1 => listGetD d as n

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
  apply Complex.ext <;> simp only [zcToC, zcScale, Int.cast_mul]
  · rw [mul_comm (D : ℝ) (a.1 : ℝ), mul_div_mul_right _ _ hD]
  · rw [mul_comm (D : ℝ) (a.2 : ℝ), mul_div_mul_right _ _ hD]

private lemma zcToC_scale_div (D1 D2 : ℤ) (s : ℤ) (a : ZC) :
    zcToC (D1 * D2) (zcScale s a) = (((s : ℝ) / (D1 : ℝ)) : ℂ) * zcToC D2 a := by
  apply Complex.ext <;>
    simp only [zcToC, zcScale, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Int.cast_mul, zero_mul, sub_zero, add_zero, div_mul_div_comm]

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

/-! ### Part 2: Memoized `List ZC` Polynomial, Autocorrelation & Root-Product Engine -/

/-- Horner polynomial evaluation on a coefficient list `[a_0, a_1, ..., a_d]`. -/
noncomputable def evalList : List ℂ → ℂ → ℂ
  | [], _ => 0
  | c :: cs, z => c + z * evalList cs z

private lemma continuous_evalList : ∀ (l : List ℂ), Continuous (evalList l)
  | [] => continuous_const
  | _ :: cs => continuous_const.add (continuous_id.mul (continuous_evalList cs))

private lemma differentiable_evalList : ∀ (l : List ℂ), Differentiable ℂ (evalList l)
  | [] => differentiable_const 0
  | _ :: cs => (differentiable_const _).add (differentiable_id.mul (differentiable_evalList cs))

private lemma evalCoeffVec_eq_evalList : ∀ {d : ℕ} (l : List ℂ) (z : ℂ),
    l.length = d + 1 →
    evalCoeffVec (fun r : Fin (d + 1) => listGetD 0 l r.val) z = evalList l z
  | 0, [a], z, _ => by
      unfold evalCoeffVec evalList listGetD
      rw [Fin.sum_univ_castSucc]
      have hf0 : (Fin.last 0 : Fin 1) = 0 := rfl
      rw [hf0]; simp
  | d + 1, a :: as, z, hlen => by
      have hlen' : as.length = d + 1 := by simp at hlen; omega
      unfold evalCoeffVec
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, listGetD, Fin.val_succ, evalList]
      have htail : (∑ i : Fin (d + 1), listGetD 0 as i.val * z ^ (i.val + 1)) =
          z * ∑ i : Fin (d + 1), listGetD 0 as i.val * z ^ i.val := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; rw [pow_succ]; ring
      rw [htail]
      have ih := evalCoeffVec_eq_evalList as z hlen'
      unfold evalCoeffVec at ih
      rw [ih]
  | 0, [], _, hlen => by simp at hlen
  | 0, _ :: _ :: _, _, hlen => by simp at hlen
  | _ + 1, [], _, hlen => by simp at hlen

/-- Root product `∏_{μ ∈ μs} (1 - (μ / Dmu) * z)`. -/
noncomputable def prodOneSubList (Dmu : ℤ) : List ZC → ℂ → ℂ
  | [], _ => 1
  | μ :: μs, z => (1 - zcToC Dmu μ * z) * prodOneSubList Dmu μs z

private lemma prodOneSubList_ne_zero {Dmu : ℤ} (hDmu : (0 : ℝ) < (Dmu : ℝ)) :
    ∀ (μs : List ZC), allList (fun μ => decide (zcNormSq μ < Dmu * Dmu)) μs = true →
      ∀ z : ℂ, ‖z‖ ≤ 1 → prodOneSubList Dmu μs z ≠ 0
  | [], _, _, _ => by simp [prodOneSubList]
  | μ :: μs, hall, z, hz => by
      simp only [allList, Bool.and_eq_true, decide_eq_true_eq] at hall
      unfold prodOneSubList
      apply mul_ne_zero _ (prodOneSubList_ne_zero hDmu μs hall.2 z hz)
      have hμ : ‖zcToC Dmu μ‖ < 1 := norm_zcToC_lt_one hDmu hall.1
      have h1 := norm_sub_norm_le (1 : ℂ) (zcToC Dmu μ * z)
      have hμz : ‖zcToC Dmu μ * z‖ ≤ ‖zcToC Dmu μ‖ := by
        rw [norm_mul]
        calc ‖zcToC Dmu μ‖ * ‖z‖ ≤ ‖zcToC Dmu μ‖ * 1 := mul_le_mul_of_nonneg_left hz (norm_nonneg _)
          _ = ‖zcToC Dmu μ‖ := mul_one _
      rw [norm_one] at h1
      exact norm_pos_iff.mp (by linarith)

/-- Pure `List ZC` polynomial multiplication by `(Dmu - μ * z)` — O(d), zero `Fin`, zero `omega`! -/
def zcMulOneSubGo (Dmu : ℤ) (μ prev : ZC) : List ZC → List ZC
  | [] => [zcSub (0, 0) (zcMul μ prev)]
  | c :: cs => zcSub (zcScale Dmu c) (zcMul μ prev) :: zcMulOneSubGo Dmu μ c cs

def zcMulOneSubList (Dmu : ℤ) (μ : ZC) (p : List ZC) : List ZC :=
  zcMulOneSubGo Dmu μ (0, 0) p

/-- Left-to-right fold expansion of `acc * ∏_{μ ∈ μs} (Dmu - μ * z)`. -/
def zcExpandRootProdFold (Dmu : ℤ) (acc : List ZC) : List ZC → List ZC
  | [] => acc
  | μ :: μs => zcExpandRootProdFold Dmu (zcMulOneSubList Dmu μ acc) μs

/-- Ground-literal step-by-step witness chain verifying `cur_0 = [p0]`,
    `cur_{i+1} = zcMulOneSubList Dmu μ_i cur_i`, ending at `gLast`.
    Every step operates strictly on ground literals (depth 1, zero call-by-name blowup!). -/
def checkExpandChain (Dmu : ℤ) : List ZC → List (List ZC) → List ZC → Bool
  | [], [cur], gLast => decide (cur = gLast)
  | μ :: μs, cur :: next :: rest, gLast =>
      decide (zcMulOneSubList Dmu μ cur = next) && checkExpandChain Dmu μs (next :: rest) gLast
  | _, _, _ => false

private lemma checkExpandChain_sound (Dmu : ℤ) :
    ∀ (μs : List ZC) (chain : List (List ZC)) (cur gLast : List ZC),
      checkExpandChain Dmu μs (cur :: chain) gLast = true →
      gLast = zcExpandRootProdFold Dmu cur μs
  | [], [], cur, gLast, h => by
      simp only [checkExpandChain, decide_eq_true_eq] at h
      exact h.symm
  | [], _ :: _, _, _, h => by simp [checkExpandChain] at h
  | _ :: _, [], _, _, h => by simp [checkExpandChain] at h
  | μ :: μs, next :: rest, cur, gLast, h => by
      simp only [checkExpandChain, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [zcExpandRootProdFold, h.1]
      exact checkExpandChain_sound Dmu μs rest next gLast h.2

private lemma evalList_zcMulOneSubGo {S Dmu : ℤ} (hDmu : (Dmu : ℝ) ≠ 0) (μ : ZC) :
    ∀ (prev : ZC) (p : List ZC) (z : ℂ),
      evalList ((zcMulOneSubGo Dmu μ prev p).map (zcToC (S * Dmu))) z =
        evalList (p.map (zcToC S)) z - zcToC Dmu μ * (zcToC S prev + z * evalList (p.map (zcToC S)) z)
  | prev, [], z => by
      simp only [zcMulOneSubGo, List.map_cons, List.map_nil, evalList, zcToC_sub, zcToC_zero,
        mul_zero, add_zero]
      rw [mul_comm S Dmu, zcToC_mul]; ring
  | prev, c :: cs, z => by
      simp only [zcMulOneSubGo, List.map_cons, evalList]
      rw [evalList_zcMulOneSubGo hDmu μ c cs z, zcToC_sub, zcToC_scale_cancel hDmu,
        mul_comm S Dmu, zcToC_mul]
      ring

private lemma zcMulOneSubGo_length (Dmu : ℤ) (μ : ZC) :
    ∀ (prev : ZC) (p : List ZC), (zcMulOneSubGo Dmu μ prev p).length = p.length + 1
  | _, [] => rfl
  | _, c :: cs => by simp [zcMulOneSubGo, zcMulOneSubGo_length Dmu μ c cs]

private lemma zcExpandRootProdFold_length (Dmu : ℤ) :
    ∀ (μs : List ZC) (acc : List ZC),
      (zcExpandRootProdFold Dmu acc μs).length = acc.length + μs.length
  | [], acc => by simp [zcExpandRootProdFold]
  | μ :: μs, acc => by
      rw [zcExpandRootProdFold, zcExpandRootProdFold_length Dmu μs,
        zcMulOneSubList, zcMulOneSubGo_length]
      simp only [List.length_cons]; omega

private lemma evalList_zcExpandRootProdFold {Dmu : ℤ} (hDmu : (Dmu : ℝ) ≠ 0) :
    ∀ (μs : List ZC) (S : ℤ) (acc : List ZC) (z : ℂ),
      evalList ((zcExpandRootProdFold Dmu acc μs).map (zcToC (S * Dmu ^ μs.length))) z =
        evalList (acc.map (zcToC S)) z * prodOneSubList Dmu μs z
  | [], S, acc, z => by
      simp [zcExpandRootProdFold, prodOneSubList]
  | μ :: μs, S, acc, z => by
      have hpow : S * Dmu ^ (μ :: μs).length = (S * Dmu) * Dmu ^ μs.length := by
        simp only [List.length_cons]; ring
      rw [hpow, zcExpandRootProdFold, evalList_zcExpandRootProdFold hDmu μs (S * Dmu),
        zcMulOneSubList, evalList_zcMulOneSubGo hDmu μ (0, 0), zcToC_zero, zero_add]
      unfold prodOneSubList
      ring

/-- Complex inner product `∑ a_k * conj(b_k)` on `List ℂ`. -/
noncomputable def dotC : List ℂ → List ℂ → ℂ
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * starRingEnd ℂ b + dotC as bs

noncomputable def autoCorrListGo (orig : List ℂ) : List ℂ → List ℂ
  | [] => []
  | c :: cs => dotC (c :: cs) orig :: autoCorrListGo orig cs

noncomputable def autoCorrList (p : List ℂ) : List ℂ :=
  autoCorrListGo p p

/-- Evaluate `Re(h_0) + 2 * ∑_{k ≥ 1} Re(h_k * z^k)` for `h = h_0 :: hs`. -/
noncomputable def evalHermList : List ℂ → ℂ → ℝ
  | [], _ => 0
  | h0 :: hs, z => h0.re + 2 * (z * evalList hs z).re

private lemma evalList_autoCorrListGo_cons (a : ℂ) (orig : List ℂ) :
    ∀ (cur : List ℂ) (z : ℂ),
      evalList (autoCorrListGo (a :: orig) cur) z =
        starRingEnd ℂ a * evalList cur z + evalList (autoCorrListGo orig cur.tail) z
  | [], z => by simp [autoCorrListGo, evalList]
  | c :: cs, z => by
      simp only [autoCorrListGo, evalList, dotC, List.tail_cons]
      rw [evalList_autoCorrListGo_cons a orig cs z]
      cases cs with
      | nil =>
        simp only [dotC, autoCorrListGo, evalList, List.tail_nil, mul_zero, add_zero]
        ring
      | cons d ds =>
        simp only [autoCorrListGo, evalList, List.tail_cons]
        ring

private lemma norm_evalList_sq_eq_evalHermList :
    ∀ (p : List ℂ) {z : ℂ}, ‖z‖ = 1 →
      ‖evalList p z‖ ^ 2 = evalHermList (autoCorrList p) z
  | [], _, _ => by simp [evalList, autoCorrList, autoCorrListGo, evalHermList]
  | a :: as, z, hz => by
      have hsq_add : ∀ x y : ℂ, ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * (starRingEnd ℂ x * y).re + ‖y‖ ^ 2 := by
        intro x y
        have h1 : ‖x + y‖ ^ 2 = ((x + y) * starRingEnd ℂ (x + y)).re := by
          rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        have h2 : ‖x‖ ^ 2 = (x * starRingEnd ℂ x).re := by
          rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        have h3 : ‖y‖ ^ 2 = (y * starRingEnd ℂ y).re := by
          rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        have h4 : (x * starRingEnd ℂ y).re = (starRingEnd ℂ x * y).re := by
          have hc : x * starRingEnd ℂ y = starRingEnd ℂ (starRingEnd ℂ x * y) := by
            have hcc : starRingEnd ℂ (starRingEnd ℂ x) = x := Complex.ext (by simp) (by simp)
            rw [map_mul, hcc]
          rw [hc, Complex.conj_re]
        rw [h1, h2, h3, map_add]
        have hexp : (x + y) * (starRingEnd ℂ x + starRingEnd ℂ y) =
            x * starRingEnd ℂ x + (x * starRingEnd ℂ y + starRingEnd ℂ x * y) + y * starRingEnd ℂ y := by
          ring
        rw [hexp]
        simp only [Complex.add_re]
        linarith
      simp only [evalList]
      rw [hsq_add, norm_mul, hz, one_mul, norm_evalList_sq_eq_evalHermList as hz]
      unfold autoCorrList
      simp only [autoCorrListGo, evalHermList, dotC]
      rw [evalList_autoCorrListGo_cons a as as z]
      have ha_norm : ‖a‖ ^ 2 = (a * starRingEnd ℂ a).re := by
        rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      have hcross : (z * (starRingEnd ℂ a * evalList as z)).re =
          (starRingEnd ℂ a * (z * evalList as z)).re := by
        congr 1; ring
      cases as with
      | nil =>
        simp only [dotC, autoCorrListGo, evalList, evalHermList, List.tail_nil,
          mul_zero, add_zero, Complex.zero_re]
        linarith
      | cons b bs =>
        simp only [autoCorrListGo, evalHermList, List.tail_cons, mul_add, Complex.add_re]
        linarith

/-- Pure-integer `List ZC` dot product and memoized autocorrelation — O(d^2), zero `Fin`, zero `omega`! -/
def zcDot : List ZC → List ZC → ZC
  | [], _ => (0, 0)
  | _, [] => (0, 0)
  | a :: as, b :: bs => zcAdd (zcMul a (zcConj b)) (zcDot as bs)

def zcAutoCorrListGo (orig : List ZC) : List ZC → List ZC
  | [] => []
  | c :: cs => zcDot (c :: cs) orig :: zcAutoCorrListGo orig cs

def zcAutoCorrList (p : List ZC) : List ZC :=
  zcAutoCorrListGo p p

private lemma zcToC_zcDot (D : ℤ) : ∀ (xs ys : List ZC),
    zcToC (D * D) (zcDot xs ys) = dotC (xs.map (zcToC D)) (ys.map (zcToC D))
  | [], _ => by simp [zcDot, dotC, zcToC_zero]
  | _ :: _, [] => by simp [zcDot, dotC, zcToC_zero]
  | a :: as, b :: bs => by
      simp only [zcDot, List.map_cons, dotC, zcToC_add, zcToC_mul, zcToC_conj]
      rw [zcToC_zcDot D as bs]

private lemma zcToC_zcAutoCorrListGo (D : ℤ) (orig : List ZC) : ∀ (cur : List ZC),
    (zcAutoCorrListGo orig cur).map (zcToC (D * D)) =
      autoCorrListGo (orig.map (zcToC D)) (cur.map (zcToC D))
  | [] => rfl
  | c :: cs => by
      simp only [zcAutoCorrListGo, List.map_cons, autoCorrListGo]
      rw [← List.map_cons, zcToC_zcDot, zcToC_zcAutoCorrListGo D orig cs]

private lemma zcToC_zcAutoCorrList (D : ℤ) (p : List ZC) :
    (zcAutoCorrList p).map (zcToC (D * D)) = autoCorrList (p.map (zcToC D)) :=
  zcToC_zcAutoCorrListGo D p p

private lemma zcAutoCorrListGo_length (orig : List ZC) : ∀ (cur : List ZC),
    (zcAutoCorrListGo orig cur).length = cur.length
  | [] => rfl
  | _ :: cs => by simp [zcAutoCorrListGo, zcAutoCorrListGo_length orig cs]

private lemma zcAutoCorrList_length (p : List ZC) : (zcAutoCorrList p).length = p.length :=
  zcAutoCorrListGo_length p p

/-! ### Part 3: Pure `List ZC` Certificate Checker & Master Soundness Theorems -/

def zcComb3 (C2D c2Num : ℤ) : List ZC → List ZC → List ZC → List ZC
  | a :: as, b :: bs, c :: cs =>
      zcSub (zcSub (zcScale C2D a) (zcScale c2Num b)) (zcScale C2D c) :: zcComb3 C2D c2Num as bs cs
  | _, _, _ => []

def zcResList (C2D c1Scaled c2Num : ℤ) (p p1 s : List ZC) : List ZC :=
  match zcComb3 C2D c2Num (zcAutoCorrList p) (zcAutoCorrList p1) (zcAutoCorrList s) with
  | [] => []
  | r0 :: rs => (r0.1 - c1Scaled, r0.2) :: rs

def zcDeltaGList (scaleP : ℤ) : List ZC → List ZC → ℤ
  | a :: as, b :: bs => zcL1 (zcSub (zcScale scaleP a) b) + zcDeltaGList scaleP as bs
  | _, _ => 0

def zcL1SumList : List ZC → ℤ
  | [] => 0
  | a :: as => zcL1 a + zcL1SumList as

/-- Single pure-`List ZC` certificate verifier checked inside Lean 4's kernel by `decide`.
    Uses ground-literal step-by-step witness chain `checkExpandChain` + constructor `intAbs`,
    guaranteeing depth-1 evaluation with ZERO call-by-name expression-tree blowup! -/
def checkIntCertList (d : ℕ) (D Dmu dmuPow C2D : ℤ)
    (p p1 s μs gLast : List ZC) (chain : List (List ZC)) (c1Scaled c2Num : ℤ) : Bool :=
  decide (dmuPow = Dmu ^ d) &&
  decide (p.length = d + 1) &&
  decide (p1.length = d + 1) &&
  decide (s.length = d + 1) &&
  decide (μs.length = d) &&
  (match p with
   | [] => false
   | p0 :: _ =>
       decide (p0 ≠ (0, 0)) &&
       allList (fun μ => decide (zcNormSq μ < Dmu * Dmu)) μs &&
       checkExpandChain Dmu μs ([p0] :: chain) gLast &&
       decide (2 * zcDeltaGList dmuPow p gLast < D * dmuPow) &&
       (match zcResList C2D c1Scaled c2Num p p1 s with
        | [] => false
        | r0 :: rs => decide (0 ≤ r0.1 - 2 * zcL1SumList rs)))

/-- Pure-`List` rounding-error checker verifying `|nr/Q - c.1/D| ≤ 1/(2D)` and
    `|ni/Q - c.2/D| ≤ 1/(2D)` for every list element. -/
def checkErrList (D Q : ℤ) : List ℤ → List ℤ → List ZC → Bool
  | [], [], [] => true
  | nr :: nrs, ni :: nis, c :: cs =>
      decide (2 * intAbs (D * nr - c.1 * Q) ≤ Q) &&
      decide (2 * intAbs (D * ni - c.2 * Q) ≤ Q) &&
      checkErrList D Q nrs nis cs
  | _, _, _ => false

noncomputable def makeCList (Q : ℤ) : List ℤ → List ℤ → List ℂ
  | nr :: nrs, ni :: nis => ⟨(nr : ℝ) / (Q : ℝ), (ni : ℝ) / (Q : ℝ)⟩ :: makeCList Q nrs nis
  | _, _ => []

private lemma makeCList_length (Q : ℤ) : ∀ (nRe nIm : List ℤ),
    nRe.length = nIm.length → (makeCList Q nRe nIm).length = nRe.length
  | [], [], _ => rfl
  | _ :: nrs, _ :: nis, h => by
      simp only [makeCList, List.length_cons] at h ⊢
      rw [makeCList_length Q nrs nis (by omega)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

private lemma err_of_checkErrList {D Q : ℤ}
    (hD : (0 : ℝ) < (D : ℝ)) (hQ : (0 : ℝ) < (Q : ℝ)) :
    ∀ (nRe nIm : List ℤ) (p : List ZC),
      checkErrList D Q nRe nIm p = true →
      ∀ z : ℂ, ‖z‖ = 1 →
        ‖evalList (makeCList Q nRe nIm) z - evalList (p.map (zcToC D)) z‖ ≤ (p.length : ℝ) / (D : ℝ)
  | [], [], [], _, _, _ => by simp [makeCList, evalList]
  | nr :: nrs, ni :: nis, c :: cs, hchk, z, hz => by
      simp only [checkErrList, Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨hre_i, him_i⟩, htail⟩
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
      have hre := hbound nr c.1 hre_i
      have him := hbound ni c.2 him_i
      have hhead : ‖(⟨(nr : ℝ) / (Q : ℝ), (ni : ℝ) / (Q : ℝ)⟩ : ℂ) - zcToC D c‖ ≤ 1 / (D : ℝ) := by
        have h1 := norm_le_abs_re_add_abs_im ((⟨(nr : ℝ) / (Q : ℝ), (ni : ℝ) / (Q : ℝ)⟩ : ℂ) - zcToC D c)
        simp only [zcToC, Complex.sub_re, Complex.sub_im] at h1
        have hhalf : 1 / (2 * (D : ℝ)) + 1 / (2 * (D : ℝ)) = 1 / (D : ℝ) := by
          rw [← add_div, show (1 : ℝ) + 1 = 2 * 1 by norm_num,
            mul_div_mul_left 1 (D : ℝ) (by norm_num : (2 : ℝ) ≠ 0)]
        linarith
      have hih := err_of_checkErrList hD hQ nrs nis cs htail z hz
      simp only [makeCList, List.map_cons, evalList, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hrew :
          ((⟨(nr : ℝ) / (Q : ℝ), (ni : ℝ) / (Q : ℝ)⟩ : ℂ) + z * evalList (makeCList Q nrs nis) z) -
          (zcToC D c + z * evalList (cs.map (zcToC D)) z) =
          ((⟨(nr : ℝ) / (Q : ℝ), (ni : ℝ) / (Q : ℝ)⟩ : ℂ) - zcToC D c) +
          z * (evalList (makeCList Q nrs nis) z - evalList (cs.map (zcToC D)) z) := by ring
      rw [hrew]
      have htri := norm_add_le ((⟨(nr : ℝ) / (Q : ℝ), (ni : ℝ) / (Q : ℝ)⟩ : ℂ) - zcToC D c)
        (z * (evalList (makeCList Q nrs nis) z - evalList (cs.map (zcToC D)) z))
      rw [norm_mul, hz, one_mul] at htri
      have hdiv : ((cs.length : ℝ) + 1) / (D : ℝ) = 1 / (D : ℝ) + (cs.length : ℝ) / (D : ℝ) := by ring
      linarith
  | [], [], _ :: _, h, _, _ => by simp [checkErrList] at h
  | [], _ :: _, _, h, _, _ => by simp [checkErrList] at h
  | _ :: _, [], _, h, _, _ => by simp [checkErrList] at h
  | _ :: _, _ :: _, [], h, _, _ => by simp [checkErrList] at h

private lemma norm_evalList_le_zcL1SumList {scale : ℤ} (hscale : (0 : ℝ) < (scale : ℝ)) :
    ∀ (rs : List ZC) {z : ℂ}, ‖z‖ = 1 →
      ‖evalList (rs.map (zcToC scale)) z‖ ≤ (zcL1SumList rs : ℝ) / (scale : ℝ)
  | [], _, _ => by simp [evalList, zcL1SumList]
  | r :: rs, z, hz => by
      simp only [List.map_cons, evalList, zcL1SumList, Int.cast_add]
      have h1 := norm_add_le (zcToC scale r) (z * evalList (rs.map (zcToC scale)) z)
      rw [norm_mul, hz, one_mul] at h1
      have h2 := norm_zcToC_le_l1 hscale r
      have h3 := norm_evalList_le_zcL1SumList hscale rs hz
      have h4 : ((zcL1 r : ℝ) + (zcL1SumList rs : ℝ)) / (scale : ℝ) =
          (zcL1 r : ℝ) / (scale : ℝ) + (zcL1SumList rs : ℝ) / (scale : ℝ) := by ring
      linarith

private lemma norm_evalList_sub_le_zcDeltaGList {D scaleP : ℤ}
    (hD : (0 : ℝ) < (D : ℝ)) (hS : (0 : ℝ) < (scaleP : ℝ)) :
    ∀ (p g : List ZC), p.length = g.length →
      ∀ {z : ℂ}, ‖z‖ = 1 →
        ‖evalList (p.map (zcToC D)) z - evalList (g.map (zcToC (D * scaleP))) z‖ ≤
          (zcDeltaGList scaleP p g : ℝ) / ((D * scaleP : ℤ) : ℝ)
  | [], [], _, _, _ => by simp [evalList, zcDeltaGList]
  | a :: as, b :: bs, hlen, z, hz => by
      have hlen' : as.length = bs.length := by simp at hlen; omega
      have hDS_pos : (0 : ℝ) < ((D * scaleP : ℤ) : ℝ) := by
        rw [Int.cast_mul]; exact mul_pos hD hS
      have hS_ne : (scaleP : ℝ) ≠ 0 := ne_of_gt hS
      simp only [List.map_cons, evalList, zcDeltaGList, Int.cast_add]
      have hrew : (zcToC D a + z * evalList (as.map (zcToC D)) z) -
          (zcToC (D * scaleP) b + z * evalList (bs.map (zcToC (D * scaleP))) z) =
          zcToC (D * scaleP) (zcSub (zcScale scaleP a) b) +
          z * (evalList (as.map (zcToC D)) z - evalList (bs.map (zcToC (D * scaleP))) z) := by
        rw [zcToC_sub, zcToC_scale_cancel hS_ne]; ring
      rw [hrew]
      have h1 := norm_add_le (zcToC (D * scaleP) (zcSub (zcScale scaleP a) b))
        (z * (evalList (as.map (zcToC D)) z - evalList (bs.map (zcToC (D * scaleP))) z))
      rw [norm_mul, hz, one_mul] at h1
      have h2 := norm_zcToC_le_l1 hDS_pos (zcSub (zcScale scaleP a) b)
      have h3 := norm_evalList_sub_le_zcDeltaGList hD hS as bs hlen' hz
      have h4 : ((zcL1 (zcSub (zcScale scaleP a) b) : ℝ) + (zcDeltaGList scaleP as bs : ℝ)) /
          ((D * scaleP : ℤ) : ℝ) =
          (zcL1 (zcSub (zcScale scaleP a) b) : ℝ) / ((D * scaleP : ℤ) : ℝ) +
          (zcDeltaGList scaleP as bs : ℝ) / ((D * scaleP : ℤ) : ℝ) := by ring
      linarith
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h

private lemma evalList_zcComb3 {D C2D c2Num : ℤ} (hC2D : (C2D : ℝ) ≠ 0) :
    ∀ (a b c : List ZC) (z : ℂ), a.length = b.length → b.length = c.length →
      evalList ((zcComb3 C2D c2Num a b c).map (zcToC (C2D * (D * D)))) z =
        evalList (a.map (zcToC (D * D))) z -
        (((c2Num : ℝ) / (C2D : ℝ)) : ℂ) * evalList (b.map (zcToC (D * D))) z -
        evalList (c.map (zcToC (D * D))) z
  | [], [], [], _, _, _ => by simp [zcComb3, evalList]
  | a :: as, b :: bs, c :: cs, z, hab, hbc => by
      have hab' : as.length = bs.length := by simp at hab; omega
      have hbc' : bs.length = cs.length := by simp at hbc; omega
      simp only [zcComb3, List.map_cons, evalList]
      rw [evalList_zcComb3 hC2D as bs cs z hab' hbc']
      have h1 : zcToC (C2D * (D * D)) (zcScale C2D a) = zcToC (D * D) a := by
        rw [mul_comm C2D (D * D), zcToC_scale_cancel hC2D]
      have h2 : zcToC (C2D * (D * D)) (zcScale c2Num b) =
          (((c2Num : ℝ) / (C2D : ℝ)) : ℂ) * zcToC (D * D) b :=
        zcToC_scale_div C2D (D * D) c2Num b
      have h3 : zcToC (C2D * (D * D)) (zcScale C2D c) = zcToC (D * D) c := by
        rw [mul_comm C2D (D * D), zcToC_scale_cancel hC2D]
      rw [zcToC_sub, zcToC_sub, h1, h2, h3]
      ring
  | [], _ :: _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _ => by simp at h
  | _ :: _, _ :: _, [], _, _, h => by simp at h

/-- Core circle positivity + zero-freeness extractor from `checkIntCertList = true`. -/
private lemma circle_bound_and_zero_free_of_checkIntCertList {d : ℕ} {D Dmu dmuPow C2D c1Scaled c2Num : ℤ}
    (hD : (0 : ℝ) < (D : ℝ)) (hDmu : (0 : ℝ) < (Dmu : ℝ)) (hC2D : (0 : ℝ) < (C2D : ℝ))
    {p p1 s μs gLast : List ZC} {chain : List (List ZC)}
    (hchk : checkIntCertList d D Dmu dmuPow C2D p p1 s μs gLast chain c1Scaled c2Num = true) :
    (∀ z : ℂ, ‖z‖ = 1 →
      (c1Scaled : ℝ) / ((C2D : ℝ) * (D : ℝ) ^ 2) +
        ((c2Num : ℝ) / (C2D : ℝ)) * ‖evalList (p1.map (zcToC D)) z‖ ^ 2 ≤
        ‖evalList (p.map (zcToC D)) z‖ ^ 2) ∧
    (∃ g : List ℂ,
      (∀ z : ℂ, ‖z‖ = 1 → ‖evalList (p.map (zcToC D)) z - evalList g z‖ ≤ 1 / 2) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → evalList g z ≠ 0)) := by
  unfold checkIntCertList at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hdmu, hp_len⟩, hp1_len⟩, hs_len⟩, hμ_len⟩, hbody⟩
  cases p with
  | nil => simp at hp_len
  | cons p0 ps =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody
    rcases hbody with ⟨⟨⟨⟨hp0_ne, hmus⟩, hchain⟩, hdel⟩, hres⟩
    have hD_ne : (D : ℝ) ≠ 0 := ne_of_gt hD
    have hDmu_ne : (Dmu : ℝ) ≠ 0 := ne_of_gt hDmu
    have hC2D_ne : (C2D : ℝ) ≠ 0 := ne_of_gt hC2D
    set scale : ℤ := C2D * (D * D)
    have hscale_pos : (0 : ℝ) < (scale : ℝ) := by
      simp only [scale, Int.cast_mul]; positivity
    refine ⟨?_, ?_⟩
    · -- Part A: Circle quadratic inequality via memoized autocorrelation + diagonal dominance
      intro z hz
      set ap : List ZC := zcAutoCorrList (p0 :: ps)
      set ap1 : List ZC := zcAutoCorrList p1
      set asL : List ZC := zcAutoCorrList s
      have hap_len : ap.length = d + 1 := by rw [zcAutoCorrList_length]; exact hp_len
      have hap1_len : ap1.length = d + 1 := by rw [zcAutoCorrList_length]; exact hp1_len
      have has_len : asL.length = d + 1 := by rw [zcAutoCorrList_length]; exact hs_len
      cases hap_eq : ap with
      | nil => rw [hap_eq] at hap_len; simp at hap_len
      | cons a0 as' =>
        cases hap1_eq : ap1 with
        | nil => rw [hap1_eq] at hap1_len; simp at hap1_len
        | cons b0 bs' =>
          cases has_eq : asL with
          | nil => rw [has_eq] at has_len; simp at has_len
          | cons c0 cs' =>
            have hres_eq : zcResList C2D c1Scaled c2Num (p0 :: ps) p1 s =
                ((zcSub (zcSub (zcScale C2D a0) (zcScale c2Num b0)) (zcScale C2D c0)).1 - c1Scaled,
                 (zcSub (zcSub (zcScale C2D a0) (zcScale c2Num b0)) (zcScale C2D c0)).2) ::
                zcComb3 C2D c2Num as' bs' cs' := by
              unfold zcResList
              change match zcComb3 C2D c2Num ap ap1 asL with | [] => [] | r0 :: rs => (r0.1 - c1Scaled, r0.2) :: rs = _
              rw [hap_eq, hap1_eq, has_eq]
              rfl
            rw [hres_eq] at hres
            simp only [decide_eq_true_eq] at hres
            set r0_base : ZC := zcSub (zcSub (zcScale C2D a0) (zcScale c2Num b0)) (zcScale C2D c0)
            set rs : List ZC := zcComb3 C2D c2Num as' bs' cs'
            have hnorm_p := norm_evalList_sq_eq_evalHermList ((p0 :: ps).map (zcToC D)) hz
            have hnorm_p1 := norm_evalList_sq_eq_evalHermList (p1.map (zcToC D)) hz
            have hnorm_s := norm_evalList_sq_eq_evalHermList (s.map (zcToC D)) hz
            rw [← zcToC_zcAutoCorrList, show zcAutoCorrList (p0 :: ps) = a0 :: as' from hap_eq] at hnorm_p
            rw [← zcToC_zcAutoCorrList, show zcAutoCorrList p1 = b0 :: bs' from hap1_eq] at hnorm_p1
            rw [← zcToC_zcAutoCorrList, show zcAutoCorrList s = c0 :: cs' from has_eq] at hnorm_s
            simp only [List.map_cons, evalHermList] at hnorm_p hnorm_p1 hnorm_s
            have has'_len : as'.length = bs'.length := by
              rw [hap_eq] at hap_len; rw [hap1_eq] at hap1_len; simp at hap_len hap1_len; omega
            have hbs'_len : bs'.length = cs'.length := by
              rw [hap1_eq] at hap1_len; rw [has_eq] at has_len; simp at hap1_len has_len; omega
            have hrs_eval := evalList_zcComb3 (D := D) (C2D := C2D) (c2Num := c2Num) hC2D_ne as' bs' cs' z has'_len hbs'_len
            have hr0_c : zcToC scale r0_base =
                zcToC (D * D) a0 - (((c2Num : ℝ) / (C2D : ℝ)) : ℂ) * zcToC (D * D) b0 - zcToC (D * D) c0 := by
              dsimp only [r0_base, scale]
              rw [zcToC_sub, zcToC_sub, zcToC_scale_div]
              rw [mul_comm C2D (D * D), zcToC_scale_cancel hC2D_ne, zcToC_scale_cancel hC2D_ne]
            have hr0_re : ((r0_base.1 - c1Scaled : ℤ) : ℝ) / (scale : ℝ) =
                (zcToC (D * D) a0).re - ((c2Num : ℝ) / (C2D : ℝ)) * (zcToC (D * D) b0).re -
                (zcToC (D * D) c0).re - (c1Scaled : ℝ) / ((C2D : ℝ) * (D : ℝ) ^ 2) := by
              have h0re : (r0_base.1 : ℝ) / (scale : ℝ) =
                  (zcToC (D * D) a0).re - ((c2Num : ℝ) / (C2D : ℝ)) * (zcToC (D * D) b0).re -
                  (zcToC (D * D) c0).re := by
                have h := congrArg Complex.re hr0_c
                simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
                  zero_mul, sub_zero] at h
                exact h
              have hdiv : ((r0_base.1 - c1Scaled : ℤ) : ℝ) / (scale : ℝ) =
                  (r0_base.1 : ℝ) / (scale : ℝ) - (c1Scaled : ℝ) / ((C2D : ℝ) * (D : ℝ) ^ 2) := by
                simp only [scale, Int.cast_sub, Int.cast_mul, ← sq, sub_div]
              linarith
            have htail_re : (z * evalList (rs.map (zcToC scale)) z).re =
                (z * evalList (as'.map (zcToC (D * D))) z).re -
                ((c2Num : ℝ) / (C2D : ℝ)) * (z * evalList (bs'.map (zcToC (D * D))) z).re -
                (z * evalList (cs'.map (zcToC (D * D))) z).re := by
              dsimp only [rs, scale]
              rw [hrs_eval, mul_sub, mul_sub]
              have hmul_c : z * ((((c2Num : ℝ) / (C2D : ℝ)) : ℂ) * evalList (bs'.map (zcToC (D * D))) z) =
                  (((c2Num : ℝ) / (C2D : ℝ)) : ℂ) * (z * evalList (bs'.map (zcToC (D * D))) z) := by ring
              rw [hmul_c]
              simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
                zero_mul, sub_zero]
            have htail_lb : -((zcL1SumList rs : ℝ) / (scale : ℝ)) ≤
                (z * evalList (rs.map (zcToC scale)) z).re := by
              have h1 := (abs_le.mp (Complex.abs_re_le_norm (z * evalList (rs.map (zcToC scale)) z))).1
              rw [norm_mul, hz, one_mul] at h1
              have h2 := norm_evalList_le_zcL1SumList hscale_pos rs hz
              linarith
            have hres_r : (0 : ℝ) ≤
                ((r0_base.1 - c1Scaled : ℤ) : ℝ) / (scale : ℝ) - 2 * ((zcL1SumList rs : ℝ) / (scale : ℝ)) := by
              have hc : (0 : ℝ) ≤ (((r0_base.1 - c1Scaled) - 2 * zcL1SumList rs : ℤ) : ℝ) := by
                exact_mod_cast hres
              have hdiv := div_nonneg hc (le_of_lt hscale_pos)
              have hrew : (((r0_base.1 - c1Scaled) - 2 * zcL1SumList rs : ℤ) : ℝ) / (scale : ℝ) =
                  ((r0_base.1 - c1Scaled : ℤ) : ℝ) / (scale : ℝ) - 2 * ((zcL1SumList rs : ℝ) / (scale : ℝ)) := by
                simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat]; ring
              linarith
            have hs_nn : 0 ≤ ‖evalList (s.map (zcToC D)) z‖ ^ 2 := sq_nonneg _
            linarith
    · -- Part B: Zero-free factored polynomial `g` within `1 / 2` on the unit circle
      have hg_eq : gLast = zcExpandRootProdFold Dmu [p0] μs :=
        checkExpandChain_sound Dmu μs chain [p0] gLast hchain
      refine ⟨gLast.map (zcToC (D * Dmu ^ d)), ?_, ?_⟩
      · intro z hz
        have hg_len : (p0 :: ps).length = gLast.length := by
          rw [hp_len, hg_eq, zcExpandRootProdFold_length, hμ_len]
          simp only [List.length_singleton]
          omega
        have hS_pos : (0 : ℝ) < ((Dmu ^ d : ℤ) : ℝ) := by
          rw [Int.cast_pow]; exact pow_pos hDmu d
        have hdist := norm_evalList_sub_le_zcDeltaGList hD hS_pos (p0 :: ps) gLast hg_len hz
        have hDS_pos : (0 : ℝ) < ((D * Dmu ^ d : ℤ) : ℝ) := by
          rw [Int.cast_mul]; exact mul_pos hD hS_pos
        rw [hdmu] at hdel
        have hdel_r : (2 : ℝ) * (zcDeltaGList (Dmu ^ d) (p0 :: ps) gLast : ℝ) <
            ((D * Dmu ^ d : ℤ) : ℝ) := by
          have hc : ((2 * zcDeltaGList (Dmu ^ d) (p0 :: ps) gLast : ℤ) : ℝ) <
              ((D * Dmu ^ d : ℤ) : ℝ) := by exact_mod_cast hdel
          simpa only [Int.cast_mul, Int.cast_ofNat] using hc
        have hle_half : (zcDeltaGList (Dmu ^ d) (p0 :: ps) gLast : ℝ) / ((D * Dmu ^ d : ℤ) : ℝ) ≤ 1 / 2 := by
          rw [div_le_iff₀ hDS_pos]; linarith
        exact le_trans hdist hle_half
      · intro z hz
        rw [hg_eq, ← hμ_len, evalList_zcExpandRootProdFold hDmu_ne μs D [p0] z]
        simp only [List.map_cons, List.map_nil, evalList, mul_zero, add_zero]
        exact mul_ne_zero (zcToC_ne_zero hD_ne hp0_ne) (prodOneSubList_ne_zero hDmu μs hmus z hz)

/-- **MASTER CONSTANT-POLYNOMIAL CERTIFICATION THEOREM** (used for Stage 1b):
    Pure-`List ZC` homotopy + Fejér-Riesz closure for `rad = 0`. -/
private theorem cert_disk_gt_one_const_list {d : ℕ} {D Dmu dmuPow Q c1Scaled : ℤ} {m : ℝ}
    (hD : (0 : ℝ) < (D : ℝ)) (hDmu : (0 : ℝ) < (Dmu : ℝ)) (hQ : (0 : ℝ) < (Q : ℝ))
    (hm : 1 < m) (hmargin : 1 + ((d + 1 : ℕ) : ℝ) / (D : ℝ) < m)
    (hc1 : m ^ 2 ≤ (c1Scaled : ℝ) / ((1 : ℝ) * (D : ℝ) ^ 2))
    (nRe nIm : List ℤ) (p s μs gLast : List ZC) (chain : List (List ZC))
    (hchk : checkIntCertList d D Dmu dmuPow 1 p (List.replicate (d + 1) (0, 0)) s μs gLast chain c1Scaled 0 = true)
    (herr : checkErrList D Q nRe nIm p = true) :
    ∀ z : ℂ, ‖z‖ ≤ 1 → 1 < ‖evalList (makeCList Q nRe nIm) z‖ := by
  have hp_len : p.length = d + 1 := by
    unfold checkIntCertList at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact hchk.1.1.1.1.2
  rcases circle_bound_and_zero_free_of_checkIntCertList hD hDmu
    (by norm_num : (0 : ℝ) < ((1 : ℤ) : ℝ)) hchk with ⟨hcircle, g, hdist_g, hg_nz⟩
  set pApp : List ℂ := p.map (zcToC D)
  set fList : List ℂ := makeCList Q nRe nIm
  have hp_bdy : ∀ z : ℂ, ‖z‖ = 1 → m ≤ ‖evalList pApp z‖ := by
    intro z hz
    have hc := hcircle z hz
    simp only [Int.cast_one, Int.cast_zero, zero_div, zero_mul, add_zero] at hc
    exact le_of_sq_le_sq_nonneg (by linarith) (norm_nonneg _) (le_trans hc1 hc)
  have hp_nz : ∀ z : ℂ, ‖z‖ ≤ 1 → evalList pApp z ≠ 0 := by
    let F0 : ℝ → ℂ → ℂ := fun t z => evalList g z + (t : ℂ) * (evalList pApp z - evalList g z)
    have hcont : Continuous (Function.uncurry F0) := by
      dsimp only [Function.uncurry, F0]
      have hc1' : Continuous (fun q : ℝ × ℂ => evalList g q.2) :=
        (continuous_evalList g).comp continuous_snd
      have hc2' : Continuous (fun q : ℝ × ℂ => evalList pApp q.2) :=
        (continuous_evalList pApp).comp continuous_snd
      have hct : Continuous (fun q : ℝ × ℂ => (q.1 : ℂ)) :=
        Complex.continuous_ofReal.comp continuous_fst
      exact hc1'.add (hct.mul (hc2'.sub hc1'))
    have hdiff : ∀ t ∈ Set.Icc (0 : ℝ) 1, Differentiable ℂ (F0 t) := fun t _ =>
      (differentiable_evalList g).add
        (((differentiable_evalList pApp).sub (differentiable_evalList g)).const_mul (t : ℂ))
    have hF0_0 : ∀ z : ℂ, ‖z‖ ≤ 1 → F0 0 z ≠ 0 := by
      intro z hz; simpa [F0] using hg_nz z hz
    have hF0_bdy : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ = 1 → (1 / 2 : ℝ) ≤ ‖F0 t z‖ := by
      intro t ht z hz
      have hrew : F0 t z = evalList pApp z - (((1 - t : ℝ) : ℂ) * (evalList pApp z - evalList g z)) := by
        dsimp only [F0]; push_cast; ring
      rw [hrew]
      have htri := norm_sub_norm_le (evalList pApp z) (((1 - t : ℝ) : ℂ) * (evalList pApp z - evalList g z))
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.2])] at htri
      have hmul : (1 - t) * ‖evalList pApp z - evalList g z‖ ≤ 1 * (1 / 2) :=
        mul_le_mul (by linarith [ht.1]) (hdist_g z hz) (norm_nonneg _) zero_le_one
      linarith [hp_bdy z hz]
    have hall := zero_free_and_lower_bound_of_homotopy zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
      hcont hdiff hF0_0 hF0_bdy
    intro z hz hzero
    have h1 := hall 1 (Set.right_mem_Icc.mpr zero_le_one) z hz
    have hF1 : F0 1 z = evalList pApp z := by dsimp only [F0]; push_cast; ring
    rw [hF1, hzero, norm_zero] at h1
    linarith
  have herr_bdy : ∀ z : ℂ, ‖z‖ = 1 → ‖evalList fList z - evalList pApp z‖ ≤ ((d + 1 : ℕ) : ℝ) / (D : ℝ) := by
    intro z hz
    have h := err_of_checkErrList hD hQ nRe nIm p herr z hz
    rwa [hp_len] at h
  let F1 : ℝ → ℂ → ℂ := fun t z => evalList pApp z + (t : ℂ) * (evalList fList z - evalList pApp z)
  have hcont1 : Continuous (Function.uncurry F1) := by
    dsimp only [Function.uncurry, F1]
    have hc1' : Continuous (fun q : ℝ × ℂ => evalList pApp q.2) :=
      (continuous_evalList pApp).comp continuous_snd
    have hc2' : Continuous (fun q : ℝ × ℂ => evalList fList q.2) :=
      (continuous_evalList fList).comp continuous_snd
    have hct : Continuous (fun q : ℝ × ℂ => (q.1 : ℂ)) :=
      Complex.continuous_ofReal.comp continuous_fst
    exact hc1'.add (hct.mul (hc2'.sub hc1'))
  have hdiff1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, Differentiable ℂ (F1 t) := fun t _ =>
    (differentiable_evalList pApp).add
      (((differentiable_evalList fList).sub (differentiable_evalList pApp)).const_mul (t : ℂ))
  have hF1_0 : ∀ z : ℂ, ‖z‖ ≤ 1 → F1 0 z ≠ 0 := by
    intro z hz; simpa [F1] using hp_nz z hz
  have hF1_bdy : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ = 1 →
      (m - ((d + 1 : ℕ) : ℝ) / (D : ℝ)) ≤ ‖F1 t z‖ := by
    intro t ht z hz
    dsimp only [F1]
    have htri := norm_sub_norm_le (evalList pApp z) (-((t : ℂ) * (evalList fList z - evalList pApp z)))
    rw [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1] at htri
    have hmul : t * ‖evalList fList z - evalList pApp z‖ ≤ 1 * (((d + 1 : ℕ) : ℝ) / (D : ℝ)) :=
      mul_le_mul ht.2 (herr_bdy z hz) (norm_nonneg _) zero_le_one
    linarith [hp_bdy z hz]
  have hall1 := zero_free_and_lower_bound_of_homotopy zero_lt_one
    (by linarith : (0 : ℝ) < m - ((d + 1 : ℕ) : ℝ) / (D : ℝ)) hcont1 hdiff1 hF1_0 hF1_bdy
  intro z hz
  have h1 := hall1 1 (Set.right_mem_Icc.mpr zero_le_one) z hz
  have hF1_1 : F1 1 z = evalList fList z := by dsimp only [F1]; push_cast; ring
  rw [hF1_1] at h1
  linarith

/-- **MASTER AFFINE-LINEAR BOX CERTIFICATION THEOREM** (used for all 6 Stage-1d leaves):
    Pure-`List ZC` homotopy + Fejér-Riesz + Young's inequality! -/
private theorem cert_disk_gt_one_linear_list {d : ℕ} {D Dmu dmuPow C2D Qfc Qp1 c1Scaled c2Num : ℤ}
    {m γ radHi : ℝ}
    (hD : (0 : ℝ) < (D : ℝ)) (hDmu : (0 : ℝ) < (Dmu : ℝ)) (hC2D : (0 : ℝ) < (C2D : ℝ))
    (hQfc : (0 : ℝ) < (Qfc : ℝ)) (hQp1 : (0 : ℝ) < (Qp1 : ℝ))
    (hm : 1 < m) (hγ : 0 < γ) (hrad : 0 ≤ radHi)
    (hmargin : 1 + ((d + 1 : ℕ) : ℝ) / (D : ℝ) + radHi * (((d + 1 : ℕ) : ℝ) / (D : ℝ)) < m)
    (hc1 : (1 + γ) * m ^ 2 ≤ (c1Scaled : ℝ) / ((C2D : ℝ) * (D : ℝ) ^ 2))
    (hc2 : (1 + 1 / γ) * radHi ^ 2 ≤ (c2Num : ℝ) / (C2D : ℝ))
    (nFcRe nFcIm nP1Re nP1Im : List ℤ) (p p1 s μs gLast : List ZC) (chain : List (List ZC))
    (hchk : checkIntCertList d D Dmu dmuPow C2D p p1 s μs gLast chain c1Scaled c2Num = true)
    (herr_fc : checkErrList D Qfc nFcRe nFcIm p = true)
    (herr_p1 : checkErrList D Qp1 nP1Re nP1Im p1 = true) :
    ∀ (δ : ℂ), ‖δ‖ ≤ radHi → ∀ z : ℂ, ‖z‖ ≤ 1 →
      1 < ‖evalList (makeCList Qfc nFcRe nFcIm) z + δ * evalList (makeCList Qp1 nP1Re nP1Im) z‖ := by
  have hlens : p.length = d + 1 ∧ p1.length = d + 1 := by
    unfold checkIntCertList at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact ⟨hchk.1.1.1.1.2, hchk.1.1.1.2⟩
  rcases circle_bound_and_zero_free_of_checkIntCertList hD hDmu hC2D hchk
    with ⟨hcircle, g, hdist_g, hg_nz⟩
  set pApp : List ℂ := p.map (zcToC D)
  set p1App : List ℂ := p1.map (zcToC D)
  set fcList : List ℂ := makeCList Qfc nFcRe nFcIm
  set f1List : List ℂ := makeCList Qp1 nP1Re nP1Im
  have hp_bdy_full : ∀ z : ℂ, ‖z‖ = 1 →
      m + radHi * ‖evalList p1App z‖ ≤ ‖evalList pApp z‖ := by
    intro z hz
    have hc := hcircle z hz
    have hy := sq_add_le_young (a := m) (b := radHi * ‖evalList p1App z‖) hγ
    have hsq : (m + radHi * ‖evalList p1App z‖) ^ 2 ≤ ‖evalList pApp z‖ ^ 2 := by
      have hterm2 : (1 + 1 / γ) * (radHi * ‖evalList p1App z‖) ^ 2 ≤
          ((c2Num : ℝ) / (C2D : ℝ)) * ‖evalList p1App z‖ ^ 2 := by
        have hrew : (1 + 1 / γ) * (radHi * ‖evalList p1App z‖) ^ 2 =
            ((1 + 1 / γ) * radHi ^ 2) * ‖evalList p1App z‖ ^ 2 := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_right hc2 (sq_nonneg _)
      linarith
    exact le_of_sq_le_sq_nonneg (add_nonneg (by linarith) (mul_nonneg hrad (norm_nonneg _)))
      (norm_nonneg _) hsq
  have hp_bdy : ∀ z : ℂ, ‖z‖ = 1 → m ≤ ‖evalList pApp z‖ := by
    intro z hz
    linarith [hp_bdy_full z hz, mul_nonneg hrad (norm_nonneg (evalList p1App z))]
  have hp_nz : ∀ z : ℂ, ‖z‖ ≤ 1 → evalList pApp z ≠ 0 := by
    let F0 : ℝ → ℂ → ℂ := fun t z => evalList g z + (t : ℂ) * (evalList pApp z - evalList g z)
    have hcont : Continuous (Function.uncurry F0) := by
      dsimp only [Function.uncurry, F0]
      have hc1' : Continuous (fun q : ℝ × ℂ => evalList g q.2) :=
        (continuous_evalList g).comp continuous_snd
      have hc2' : Continuous (fun q : ℝ × ℂ => evalList pApp q.2) :=
        (continuous_evalList pApp).comp continuous_snd
      have hct : Continuous (fun q : ℝ × ℂ => (q.1 : ℂ)) :=
        Complex.continuous_ofReal.comp continuous_fst
      exact hc1'.add (hct.mul (hc2'.sub hc1'))
    have hdiff : ∀ t ∈ Set.Icc (0 : ℝ) 1, Differentiable ℂ (F0 t) := fun t _ =>
      (differentiable_evalList g).add
        (((differentiable_evalList pApp).sub (differentiable_evalList g)).const_mul (t : ℂ))
    have hF0_0 : ∀ z : ℂ, ‖z‖ ≤ 1 → F0 0 z ≠ 0 := by
      intro z hz; simpa [F0] using hg_nz z hz
    have hF0_bdy : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ = 1 → (1 / 2 : ℝ) ≤ ‖F0 t z‖ := by
      intro t ht z hz
      have hrew : F0 t z = evalList pApp z - (((1 - t : ℝ) : ℂ) * (evalList pApp z - evalList g z)) := by
        dsimp only [F0]; push_cast; ring
      rw [hrew]
      have htri := norm_sub_norm_le (evalList pApp z) (((1 - t : ℝ) : ℂ) * (evalList pApp z - evalList g z))
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.2])] at htri
      have hmul : (1 - t) * ‖evalList pApp z - evalList g z‖ ≤ 1 * (1 / 2) :=
        mul_le_mul (by linarith [ht.1]) (hdist_g z hz) (norm_nonneg _) zero_le_one
      linarith [hp_bdy z hz]
    have hall := zero_free_and_lower_bound_of_homotopy zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
      hcont hdiff hF0_0 hF0_bdy
    intro z hz hzero
    have h1 := hall 1 (Set.right_mem_Icc.mpr zero_le_one) z hz
    have hF1 : F0 1 z = evalList pApp z := by dsimp only [F0]; push_cast; ring
    rw [hF1, hzero, norm_zero] at h1
    linarith
  have herr_fc_bdy : ∀ z : ℂ, ‖z‖ = 1 → ‖evalList fcList z - evalList pApp z‖ ≤ ((d + 1 : ℕ) : ℝ) / (D : ℝ) := by
    intro z hz
    have h := err_of_checkErrList hD hQfc nFcRe nFcIm p herr_fc z hz
    rwa [hlens.1] at h
  have herr_p1_bdy : ∀ z : ℂ, ‖z‖ = 1 → ‖evalList f1List z - evalList p1App z‖ ≤ ((d + 1 : ℕ) : ℝ) / (D : ℝ) := by
    intro z hz
    have h := err_of_checkErrList hD hQp1 nP1Re nP1Im p1 herr_p1 z hz
    rwa [hlens.2] at h
  intro δ hδ
  let Ptarget : ℂ → ℂ := fun z => evalList fcList z + δ * evalList f1List z
  let F1 : ℝ → ℂ → ℂ := fun t z => evalList pApp z + (t : ℂ) * (Ptarget z - evalList pApp z)
  have hPt_cont : Continuous Ptarget :=
    (continuous_evalList fcList).add (continuous_const.mul (continuous_evalList f1List))
  have hPt_diff : Differentiable ℂ Ptarget :=
    (differentiable_evalList fcList).add ((differentiable_evalList f1List).const_mul δ)
  have hcont1 : Continuous (Function.uncurry F1) := by
    dsimp only [Function.uncurry, F1]
    have hc1' : Continuous (fun q : ℝ × ℂ => evalList pApp q.2) :=
      (continuous_evalList pApp).comp continuous_snd
    have hc2' : Continuous (fun q : ℝ × ℂ => Ptarget q.2) := hPt_cont.comp continuous_snd
    have hct : Continuous (fun q : ℝ × ℂ => (q.1 : ℂ)) :=
      Complex.continuous_ofReal.comp continuous_fst
    exact hc1'.add (hct.mul (hc2'.sub hc1'))
  have hdiff1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, Differentiable ℂ (F1 t) := fun t _ =>
    (differentiable_evalList pApp).add ((hPt_diff.sub (differentiable_evalList pApp)).const_mul (t : ℂ))
  have hF1_0 : ∀ z : ℂ, ‖z‖ ≤ 1 → F1 0 z ≠ 0 := by
    intro z hz; simpa [F1] using hp_nz z hz
  set eps : ℝ := ((d + 1 : ℕ) : ℝ) / (D : ℝ) + radHi * (((d + 1 : ℕ) : ℝ) / (D : ℝ))
  have hF1_bdy : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ = 1 → (m - eps) ≤ ‖F1 t z‖ := by
    intro t ht z hz
    dsimp only [F1]
    have htri := norm_sub_norm_le (evalList pApp z) (-((t : ℂ) * (Ptarget z - evalList pApp z)))
    rw [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1] at htri
    have hdiff_le : ‖Ptarget z - evalList pApp z‖ ≤ eps + radHi * ‖evalList p1App z‖ := by
      have hdecomp : Ptarget z - evalList pApp z =
          (evalList fcList z - evalList pApp z) +
          (δ * (evalList f1List z - evalList p1App z) + δ * evalList p1App z) := by
        dsimp only [Ptarget]; ring
      rw [hdecomp]
      have h1 := norm_add_le (evalList fcList z - evalList pApp z)
        (δ * (evalList f1List z - evalList p1App z) + δ * evalList p1App z)
      have h2 := norm_add_le (δ * (evalList f1List z - evalList p1App z)) (δ * evalList p1App z)
      rw [norm_mul, norm_mul] at h2
      have h3 : ‖δ‖ * ‖evalList f1List z - evalList p1App z‖ ≤ radHi * (((d + 1 : ℕ) : ℝ) / (D : ℝ)) :=
        mul_le_mul hδ (herr_p1_bdy z hz) (norm_nonneg _) hrad
      have h4 : ‖δ‖ * ‖evalList p1App z‖ ≤ radHi * ‖evalList p1App z‖ :=
        mul_le_mul_of_nonneg_right hδ (norm_nonneg _)
      have h5 := herr_fc_bdy z hz
      dsimp only [eps]
      linarith
    have hmul : t * ‖Ptarget z - evalList pApp z‖ ≤ 1 * (eps + radHi * ‖evalList p1App z‖) :=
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

private lemma boxNodeClosed_mono_R {k m : ℕ} {hkm : (k + 1) + m = 10}
    {boxes : Fin k → PolarBox} {R R' : ℝ} {ordFrom : ℕ} {reqOut reqW1 : Bool}
    (hRR' : R ≤ R') (h : BoxNodeClosed hkm boxes R' ordFrom reqOut reqW1) :
    BoxNodeClosed hkm boxes R ordFrom reqOut reqW1 := by
  intro v z hv hz hord htail hout hw1
  exact h v z hv (fun t => le_trans (hz t) hRR') hord htail hout hw1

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

private def choose9List : List ℤ := [1, 9, 36, 84, 126, 126, 84, 36, 9, 1]

private lemma choose9List_eq (r : Fin 10) :
    listGetD 0 choose9List r.val = (Nat.choose 9 r.val : ℤ) := by
  fin_cases r <;> decide

private def a1bNumList : List ℤ :=
  [55000000000, -115500000000, 161700000000, -158466000000, 110926200000,
   -55463100000, 19412085000, -4529486500, 634128110, -40353607]

private def zeroList10 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def stage1bPList : List ZC :=
  [(55000, 0), (-115500, 0), (161700, 0), (-158466, 0), (110926, 0),
   (-55463, 0), (19412, 0), (-4529, 0), (634, 0), (-40, 0)]

private def stage1bMusList : List ZC :=
  [(49, 0), (54, -48), (66, -22), (48, -86), (17, -174),
   (66, 22), (54, 48), (48, 86), (17, 174)]

private def stage1bSList : List ZC :=
  [(-52, 0), (809, 0), (-5656, 0), (23573, 0), (-64922, 0),
   (123639, 0), (-165423, 0), (154944, 0), (-100197, 0), (42378, 0)]

private def stage1b_gLast : List ZC :=
  [(28160000000000000000000000, 0), (-58995200000000000000000000, 0), (82491200000000000000000000, 0), (-80738398400000000000000000, 0), (56446773222400000000000000, 0), (-28185387121408000000000000, 0), (9849572334764800000000000, 0), (-2293883999933680000000000, 0), (320487402746808000000000, 0), (-20186952845598000000000, 0)]

private def stage1b_chain : List (List ZC) := [
  [(11000000, 0), (-2695000, 0)],
  [(2200000000, 0), (-1133000000, 528000000), (145530000, -129360000)],
  [(440000000000, 0), (-371800000000, 154000000000), (92268000000, -85646000000), (-6759060000, 11739420000)],
  [(88000000000000, 0), (-95480000000000, 68640000000000), (23056000000000, -56496000000000), (1584880000000, 14393940000000), (-685155240000, -1144771320000)],
  [(17600000000000000, 0), (-20592000000000000, 29040000000000000), (-5709000000000000, -29079600000000000), (9755328000000000, 7850964000000000), (-2668519568000000, -197882124000000), (210837848760000, -99755899320000)],
  [(3520000000000000000, 0), (-5280000000000000000, 5420800000000000000), (856152000000000000, -7279536000000000000), (1688108400000000000, 3615044400000000000), (-1004834353600000000, -772357264800000000), (213936454512000000, 51816470816000000), (-16109927803200000, 1945456682400000)],
  [(704000000000000000000, 0), (-1246080000000000000000, 915200000000000000000), (716548800000000000000, -1495190400000000000000), (-58028256000000000000, 1075008528000000000000), (-118602593120000000000, -430713053760000000000), (59975197286400000000, 100302635435200000000), (-12287363505120000000, -12677947904160000000), (963318022128000000, 668221873704000000)],
  [(140800000000000000000000, 0), (-283008000000000000000000, 122496000000000000000000), (281828800000000000000000, -235804800000000000000000), (-174586368000000000000000, 225147648000000000000000), (71515571072000000000000, -132752590080000000000000), (-19353358696320000000000, 50934576675840000000000), (3289744476656000000000, -12507983048352000000000), (-307846467086400000000, 1798899135580800000000), (11227816076400000000, -114919999840800000000)],
  [(28160000000000000000000000, 0), (-58995200000000000000000000, 0), (82491200000000000000000000, 0), (-80738398400000000000000000, 0), (56446773222400000000000000, 0), (-28185387121408000000000000, 0), (9849572334764800000000000, 0), (-2293883999933680000000000, 0), (320487402746808000000000, 0), (-20186952845598000000000, 0)]
]

def checkA1bSpecList : ℕ → List ℤ → List ℤ → Bool
  | _, [], [] => true
  | r, n :: ns, c :: cs =>
      decide (n * (((r + 1) * (r + 2) : ℕ) : ℤ) * (10 : ℤ) ^ r =
        c * (7 : ℤ) ^ r * 11 * (-1 : ℤ) ^ r * Q1b) && checkA1bSpecList (r + 1) ns cs
  | _, _, _ => false

private lemma checkA1bSpecList_get : ∀ (k : ℕ) (ns cs : List ℤ),
    checkA1bSpecList k ns cs = true →
    ∀ i : ℕ, i < ns.length →
      listGetD 0 ns i * ((((k + i) + 1) * ((k + i) + 2) : ℕ) : ℤ) * (10 : ℤ) ^ (k + i) =
        listGetD 0 cs i * (7 : ℤ) ^ (k + i) * 11 * (-1 : ℤ) ^ (k + i) * Q1b
  | _, [], [], _, _, hi => by simp at hi
  | _, [], _ :: _, h, _, _ => by simp [checkA1bSpecList] at h
  | _, _ :: _, [], h, _, _ => by simp [checkA1bSpecList] at h
  | k, n :: ns, c :: cs, h, 0, _ => by
      simp only [checkA1bSpecList, Bool.and_eq_true, decide_eq_true_eq] at h
      simpa [listGetD] using h.1
  | k, _ :: ns, _ :: cs, h, i + 1, hi => by
      simp only [checkA1bSpecList, Bool.and_eq_true, decide_eq_true_eq] at h
      have hi' : i < ns.length := by simp at hi; omega
      have ih := checkA1bSpecList_get (k + 1) ns cs h.2 i hi'
      have heq : k + (i + 1) = (k + 1) + i := by omega
      simpa [listGetD, heq] using ih

private lemma a1bNumList_spec : checkA1bSpecList 0 a1bNumList choose9List = true := by decide

private lemma stage1b_cert_ok :
    checkIntCertList 9 10000 200 512000000000000000000 1 stage1bPList (List.replicate 10 (0, 0)) stage1bSList
      stage1bMusList stage1b_gLast stage1b_chain 102010000 0 = true := by decide

private lemma stage1b_err_ok :
    checkErrList 10000 Q1b a1bNumList zeroList10 stage1bPList = true := by decide

private lemma listGetD_makeCList (Q : ℤ) : ∀ (nRe nIm : List ℤ) (i : ℕ),
    i < nRe.length → nRe.length = nIm.length →
    listGetD 0 (makeCList Q nRe nIm) i =
      ⟨(listGetD 0 nRe i : ℝ) / (Q : ℝ), (listGetD 0 nIm i : ℝ) / (Q : ℝ)⟩
  | [], [], _, hi, _ => by simp at hi
  | nr :: nrs, ni :: nis, 0, _, _ => by simp [makeCList, listGetD]
  | _ :: nrs, _ :: nis, i + 1, hi, hlen => by
      simp only [makeCList, listGetD]
      exact listGetD_makeCList Q nrs nis i (by simp at hi; omega) (by simp at hlen; omega)
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h

private lemma listGetD_zeroList10 (r : Fin 10) : listGetD 0 zeroList10 r.val = 0 := by
  fin_cases r <;> rfl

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
        listGetD 0 (makeCList Q1b a1bNumList zeroList10) r.val := by
    intro r
    have hsp := checkA1bSpecList_get 0 a1bNumList choose9List a1bNumList_spec r.val (by simpa [a1bNumList] using r.isLt)
    simp only [Nat.zero_add, choose9List_eq r] at hsp
    have hsp_c :
        (listGetD 0 a1bNumList r.val : ℂ) * (((r.val + 1 : ℕ) : ℂ) * ((r.val + 2 : ℕ) : ℂ)) * (10 : ℂ) ^ r.val =
        (Nat.choose 9 r.val : ℂ) * (7 : ℂ) ^ r.val * 11 * (-1 : ℂ) ^ r.val * (Q1b : ℂ) := by
      have hc : ((listGetD 0 a1bNumList r.val * (((r.val + 1) * (r.val + 2) : ℕ) : ℤ) * (10 : ℤ) ^ r.val : ℤ) : ℂ) =
          (((Nat.choose 9 r.val : ℤ) * (7 : ℤ) ^ r.val * 11 * (-1 : ℤ) ^ r.val * Q1b : ℤ) : ℂ) := by
        exact_mod_cast hsp
      push_cast at hc; exact hc
    have hQ_ne : (Q1b : ℂ) ≠ 0 := by unfold Q1b; norm_num
    have hd1 : (((r.val + 1 : ℕ) : ℂ) * ((r.val + 2 : ℕ) : ℂ)) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
    have hd2 : (10 : ℂ) ^ r.val ≠ 0 := pow_ne_zero r.val (by norm_num)
    have hval : kvarComboPolyVec 11 1 9 (7 / 10) (prependOne (Fin.elim0 : Fin 0 → ℂ)) (fun _ => 1) r =
        (listGetD 0 a1bNumList r.val : ℂ) / (Q1b : ℂ) := by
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
      rw [h710]; symm; rw [div_eq_iff hQ_ne]
      have hmul : (listGetD 0 a1bNumList r.val : ℂ) *
            ((((r.val + 1 : ℕ) : ℂ) * ((r.val + 2 : ℕ) : ℂ)) * (10 : ℂ) ^ r.val) =
          ((Nat.choose 9 r.val : ℂ) * ((7 : ℂ) ^ r.val / (10 : ℂ) ^ r.val) *
            ((11 : ℂ) * (-1 : ℂ) ^ r.val / (((r.val + 1 : ℕ) : ℂ) * ((r.val + 2 : ℕ) : ℂ))) * (Q1b : ℂ)) *
            ((((r.val + 1 : ℕ) : ℂ) * ((r.val + 2 : ℕ) : ℂ)) * (10 : ℂ) ^ r.val) := by
        calc (listGetD 0 a1bNumList r.val : ℂ) * ((((r.val + 1 : ℕ) : ℂ) * ((r.val + 2 : ℕ) : ℂ)) * (10 : ℂ) ^ r.val)
            = (listGetD 0 a1bNumList r.val : ℂ) * (((r.val + 1 : ℕ) : ℂ) * ((r.val + 2 : ℕ) : ℂ)) * (10 : ℂ) ^ r.val := by ring
          _ = (Nat.choose 9 r.val : ℂ) * (7 : ℂ) ^ r.val * 11 * (-1 : ℂ) ^ r.val * (Q1b : ℂ) := hsp_c
          _ = (Nat.choose 9 r.val : ℂ) * (((7 : ℂ) ^ r.val / (10 : ℂ) ^ r.val) * (10 : ℂ) ^ r.val) *
              (((11 : ℂ) * (-1 : ℂ) ^ r.val / (((r.val + 1 : ℕ) : ℂ) * ((r.val + 2 : ℕ) : ℂ))) *
                (((r.val + 1 : ℕ) : ℂ) * ((r.val + 2 : ℕ) : ℂ))) * (Q1b : ℂ) := by
              rw [div_mul_cancel₀ _ hd2, div_mul_cancel₀ _ hd1]
          _ = _ := by ring
      exact mul_right_cancel₀ (mul_ne_zero hd1 hd2) hmul
    rw [hval, listGetD_makeCList Q1b a1bNumList zeroList10 r.val (by simpa [a1bNumList] using r.isLt) rfl,
      listGetD_zeroList10 r]
    apply Complex.ext
    · rw [← Complex.ofReal_intCast, ← Complex.ofReal_intCast, ← Complex.ofReal_div, Complex.ofReal_re]
    · rw [← Complex.ofReal_intCast, ← Complex.ofReal_intCast, ← Complex.ofReal_div, Complex.ofReal_im]; simp
  intro ζ hζ
  have heq_f : evalCoeffVec (kvarComboPolyVec 11 1 9 (7 / 10) (prependOne (Fin.elim0 : Fin 0 → ℂ)) (fun _ => 1)) ζ =
      evalList (makeCList Q1b a1bNumList zeroList10) ζ := by
    have hfun : kvarComboPolyVec 11 1 9 (7 / 10) (prependOne (Fin.elim0 : Fin 0 → ℂ)) (fun _ => 1) =
        fun r : Fin 10 => listGetD 0 (makeCList Q1b a1bNumList zeroList10) r.val := funext hcoeff
    rw [hfun]
    exact evalCoeffVec_eq_evalList (makeCList Q1b a1bNumList zeroList10) ζ
      (by rw [makeCList_length _ _ _ rfl]; rfl)
  rw [heq_f]
  exact cert_disk_gt_one_const_list
    (d := 9) (D := 10000) (Dmu := 200) (dmuPow := 512000000000000000000) (Q := Q1b) (c1Scaled := 102010000) (m := 101 / 100)
    (by norm_num) (by norm_num) (by unfold Q1b; norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    a1bNumList zeroList10 stage1bPList stage1bSList stage1bMusList stage1b_gLast stage1b_chain
    stage1b_cert_ok stage1b_err_ok ζ hζ

/-! ### Part 7: Pure-Kernel Proof of Stage 1d (`stage1d_q0.bin` & `stage1d_q1.bin` — 6 leaves + 4 splits) -/

private def Q1d : ℤ := 2304000000000

private def choose8List : List ℤ := [1, 8, 28, 56, 70, 56, 28, 8, 1]

private lemma choose8List_eq (r : Fin 9) :
    listGetD 0 choose8List r.val = (Nat.choose 8 r.val : ℤ) := by
  fin_cases r <;> decide

private def p0Num1dList : List ℤ :=
  [12672000000000, -21964800000000, 24984960000000, -19488268800000, 10556145600000,
   -3920854080000, 955708182000, -138046737400, 8973037931]

private def p1Num1dList : List ℤ :=
  [-4224000000000, 10982400000000, -14990976000000, 12992179200000, -7540104000000,
   2940640560000, -743328586000, 110437389920, -7341576489]

private def zeroList9 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0]

private def p1List1d : List ZC :=
  [(-18333, 0), (47667, 0), (-65065, 0), (56390, 0), (-32726, 0),
   (12763, 0), (-3226, 0), (479, 0), (-32, 0)]

def checkP0SpecList : ℕ → List ℤ → List ℤ → Bool
  | _, [], [] => true
  | r, n :: ns, c :: cs =>
      decide (n * (((r + 1) * (r + 2) : ℕ) : ℤ) * (20 : ℤ) ^ r =
        c * (13 : ℤ) ^ r * 11 * (-1 : ℤ) ^ r * Q1d) && checkP0SpecList (r + 1) ns cs
  | _, _, _ => false

def checkP1SpecList : ℕ → List ℤ → List ℤ → Bool
  | _, [], [] => true
  | r, n :: ns, c :: cs =>
      decide (n * (((r + 2) * (r + 3) : ℕ) : ℤ) * (20 : ℤ) ^ r =
        -(c * (13 : ℤ) ^ r * 11 * (-1 : ℤ) ^ r * Q1d)) && checkP1SpecList (r + 1) ns cs
  | _, _, _ => false

private lemma checkP0SpecList_get : ∀ (k : ℕ) (ns cs : List ℤ),
    checkP0SpecList k ns cs = true →
    ∀ i : ℕ, i < ns.length →
      listGetD 0 ns i * ((((k + i) + 1) * ((k + i) + 2) : ℕ) : ℤ) * (20 : ℤ) ^ (k + i) =
        listGetD 0 cs i * (13 : ℤ) ^ (k + i) * 11 * (-1 : ℤ) ^ (k + i) * Q1d
  | _, [], [], _, _, hi => by simp at hi
  | _, [], _ :: _, h, _, _ => by simp [checkP0SpecList] at h
  | _, _ :: _, [], h, _, _ => by simp [checkP0SpecList] at h
  | k, n :: ns, c :: cs, h, 0, _ => by
      simp only [checkP0SpecList, Bool.and_eq_true, decide_eq_true_eq] at h
      simpa [listGetD] using h.1
  | k, _ :: ns, _ :: cs, h, i + 1, hi => by
      simp only [checkP0SpecList, Bool.and_eq_true, decide_eq_true_eq] at h
      have hi' : i < ns.length := by simp at hi; omega
      have ih := checkP0SpecList_get (k + 1) ns cs h.2 i hi'
      have heq : k + (i + 1) = (k + 1) + i := by omega
      simpa [listGetD, heq] using ih

private lemma checkP1SpecList_get : ∀ (k : ℕ) (ns cs : List ℤ),
    checkP1SpecList k ns cs = true →
    ∀ i : ℕ, i < ns.length →
      listGetD 0 ns i * ((((k + i) + 2) * ((k + i) + 3) : ℕ) : ℤ) * (20 : ℤ) ^ (k + i) =
        -(listGetD 0 cs i * (13 : ℤ) ^ (k + i) * 11 * (-1 : ℤ) ^ (k + i) * Q1d)
  | _, [], [], _, _, hi => by simp at hi
  | _, [], _ :: _, h, _, _ => by simp [checkP1SpecList] at h
  | _, _ :: _, [], h, _, _ => by simp [checkP1SpecList] at h
  | k, n :: ns, c :: cs, h, 0, _ => by
      simp only [checkP1SpecList, Bool.and_eq_true, decide_eq_true_eq] at h
      simpa [listGetD] using h.1
  | k, _ :: ns, _ :: cs, h, i + 1, hi => by
      simp only [checkP1SpecList, Bool.and_eq_true, decide_eq_true_eq] at h
      have hi' : i < ns.length := by simp at hi; omega
      have ih := checkP1SpecList_get (k + 1) ns cs h.2 i hi'
      have heq : k + (i + 1) = (k + 1) + i := by omega
      simpa [listGetD, heq] using ih

private lemma p0Num1dList_spec : checkP0SpecList 0 p0Num1dList choose8List = true := by decide
private lemma p1Num1dList_spec : checkP1SpecList 0 p1Num1dList choose8List = true := by decide

private lemma p1List1d_err_ok :
    checkErrList 10000 Q1d p1Num1dList zeroList9 p1List1d = true := by decide

def linCombList (a b : ℤ) : List ℤ → List ℤ → List ℤ
  | x :: xs, y :: ys => (a * x + b * y) :: linCombList a b xs ys
  | _, _ => []

def scaleIntList (a : ℤ) : List ℤ → List ℤ
  | [] => []
  | x :: xs => (a * x) :: scaleIntList a xs

private lemma linCombList_length (a b : ℤ) : ∀ (xs ys : List ℤ),
    xs.length = ys.length → (linCombList a b xs ys).length = xs.length
  | [], [], _ => rfl
  | _ :: xs, _ :: ys, h => by
      simp only [linCombList, List.length_cons] at h ⊢
      rw [linCombList_length a b xs ys (by omega)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

private lemma scaleIntList_length (a : ℤ) : ∀ (xs : List ℤ),
    (scaleIntList a xs).length = xs.length
  | [] => rfl
  | _ :: xs => by simp [scaleIntList, scaleIntList_length a xs]

private lemma listGetD_linCombList (a b : ℤ) : ∀ (xs ys : List ℤ) (i : ℕ),
    i < xs.length → xs.length = ys.length →
    listGetD 0 (linCombList a b xs ys) i = a * listGetD 0 xs i + b * listGetD 0 ys i
  | [], [], _, hi, _ => by simp at hi
  | _ :: _, _ :: _, 0, _, _ => by simp [linCombList, listGetD]
  | _ :: xs, _ :: ys, i + 1, hi, h => by
      simp only [linCombList, listGetD]
      exact listGetD_linCombList a b xs ys i (by simp at hi; omega) (by simp at h; omega)
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h

private lemma listGetD_scaleIntList (a : ℤ) : ∀ (xs : List ℤ) (i : ℕ),
    i < xs.length →
    listGetD 0 (scaleIntList a xs) i = a * listGetD 0 xs i
  | [], _, hi => by simp at hi
  | _ :: _, 0, _ => by simp [scaleIntList, listGetD]
  | _ :: xs, i + 1, hi => by
      simp only [scaleIntList, listGetD]
      exact listGetD_scaleIntList a xs i (by simp at hi; omega)

private lemma listGetD_zeroList9 (r : Fin 9) : listGetD 0 zeroList9 r.val = 0 := by
  fin_cases r <;> rfl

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
    (pList sList musList gLast : List ZC) (chain : List (List ZC))
    (hchk : checkIntCertList 8 10000 200 2560000000000000000 10000 pList p1List1d sList musList gLast chain c1Scaled c2Num = true)
    (herr : checkErrList 10000 (Q1d * vcDen)
      (linCombList vcDen vcReNum p0Num1dList p1Num1dList)
      (scaleIntList vcImNum p1Num1dList) pList = true) :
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
  set nFcRe : List ℤ := linCombList vcDen vcReNum p0Num1dList p1Num1dList
  set nFcIm : List ℤ := scaleIntList vcImNum p1Num1dList
  set fcList : List ℂ := makeCList (Q1d * vcDen) nFcRe nFcIm
  set f1List : List ℂ := makeCList Q1d p1Num1dList zeroList9
  have hQ1d_pos : (0 : ℝ) < (Q1d : ℝ) := by unfold Q1d; norm_num
  have hQ1d_ne : (Q1d : ℂ) ≠ 0 := by unfold Q1d; norm_num
  have hvcDen_r_ne : (vcDen : ℝ) ≠ 0 := ne_of_gt hvcDen
  have hnFcRe_len : nFcRe.length = 9 := by
    dsimp only [nFcRe]; rw [linCombList_length _ _ _ _ rfl]; rfl
  have hnFcIm_len : nFcIm.length = 9 := by
    dsimp only [nFcIm]; rw [scaleIntList_length]; rfl
  have hfcList_len : fcList.length = 9 := by
    dsimp only [fcList]; rw [makeCList_length _ _ _ (by rw [hnFcRe_len, hnFcIm_len])]; exact hnFcRe_len
  have hf1List_len : f1List.length = 9 := by
    dsimp only [f1List]; rw [makeCList_length _ _ _ rfl]; rfl
  have hpoly_eq : ∀ ζ : ℂ,
      evalCoeffVec (kvarComboPolyVec 11 2 8 (13 / 20) (prependOne v) alpha10) ζ =
        evalList fcList ζ + (v 0 - B.center) * evalList f1List ζ := by
    intro ζ
    rw [← evalCoeffVec_eq_evalList fcList ζ hfcList_len,
      ← evalCoeffVec_eq_evalList f1List ζ hf1List_len]
    unfold evalCoeffVec
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro r _
    have hsp0 := checkP0SpecList_get 0 p0Num1dList choose8List p0Num1dList_spec r.val (by simpa [p0Num1dList] using r.isLt)
    have hsp1 := checkP1SpecList_get 0 p1Num1dList choose8List p1Num1dList_spec r.val (by simpa [p1Num1dList] using r.isLt)
    simp only [Nat.zero_add, choose8List_eq r] at hsp0 hsp1
    have hsp0_c :
        (listGetD 0 p0Num1dList r.val : ℂ) * (((r.val + 1 : ℕ) : ℂ) * ((r.val + 2 : ℕ) : ℂ)) * (20 : ℂ) ^ r.val =
        (Nat.choose 8 r.val : ℂ) * (13 : ℂ) ^ r.val * 11 * (-1 : ℂ) ^ r.val * (Q1d : ℂ) := by
      have hc : ((listGetD 0 p0Num1dList r.val * (((r.val + 1) * (r.val + 2) : ℕ) : ℤ) * (20 : ℤ) ^ r.val : ℤ) : ℂ) =
          (((Nat.choose 8 r.val : ℤ) * (13 : ℤ) ^ r.val * 11 * (-1 : ℤ) ^ r.val * Q1d : ℤ) : ℂ) := by
        exact_mod_cast hsp0
      push_cast at hc; exact hc
    have hsp1_c :
        (listGetD 0 p1Num1dList r.val : ℂ) * (((r.val + 2 : ℕ) : ℂ) * ((r.val + 3 : ℕ) : ℂ)) * (20 : ℂ) ^ r.val =
        -((Nat.choose 8 r.val : ℂ) * (13 : ℂ) ^ r.val * 11 * (-1 : ℂ) ^ r.val * (Q1d : ℂ)) := by
      have hc : ((listGetD 0 p1Num1dList r.val * (((r.val + 2) * (r.val + 3) : ℕ) : ℤ) * (20 : ℤ) ^ r.val : ℤ) : ℂ) =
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
        (listGetD 0 p0Num1dList r.val : ℂ) / (Q1d : ℂ) := by
      have h1320 : (((13 / 20 : ℝ) : ℂ)) ^ r.val = (13 : ℂ) ^ r.val / (20 : ℂ) ^ r.val := by
        push_cast; exact div_pow 13 20 r.val
      rw [h1320]; symm; rw [div_eq_iff hQ1d_ne]
      have hmul : (listGetD 0 p0Num1dList r.val : ℂ) *
            ((((r.val + 1 : ℕ) : ℂ) * ((r.val + 2 : ℕ) : ℂ)) * (20 : ℂ) ^ r.val) =
          ((Nat.choose 8 r.val : ℂ) * ((13 : ℂ) ^ r.val / (20 : ℂ) ^ r.val) *
            ((11 : ℂ) * (-1 : ℂ) ^ r.val / (((r.val + 1 : ℕ) : ℂ) * ((r.val + 2 : ℕ) : ℂ))) * (Q1d : ℂ)) *
            ((((r.val + 1 : ℕ) : ℂ) * ((r.val + 2 : ℕ) : ℂ)) * (20 : ℂ) ^ r.val) := by
        calc (listGetD 0 p0Num1dList r.val : ℂ) * ((((r.val + 1 : ℕ) : ℂ) * ((r.val + 2 : ℕ) : ℂ)) * (20 : ℂ) ^ r.val)
            = (listGetD 0 p0Num1dList r.val : ℂ) * (((r.val + 1 : ℕ) : ℂ) * ((r.val + 2 : ℕ) : ℂ)) * (20 : ℂ) ^ r.val := by ring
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
        (listGetD 0 p1Num1dList r.val : ℂ) / (Q1d : ℂ) := by
      have h1320 : (((13 / 20 : ℝ) : ℂ)) ^ r.val = (13 : ℂ) ^ r.val / (20 : ℂ) ^ r.val := by
        push_cast; exact div_pow 13 20 r.val
      rw [h1320]; symm; rw [div_eq_iff hQ1d_ne]
      have hmul : (listGetD 0 p1Num1dList r.val : ℂ) *
            ((((r.val + 2 : ℕ) : ℂ) * ((r.val + 3 : ℕ) : ℂ)) * (20 : ℂ) ^ r.val) =
          (-((Nat.choose 8 r.val : ℂ) * ((13 : ℂ) ^ r.val / (20 : ℂ) ^ r.val) *
            ((11 : ℂ) * (-1 : ℂ) ^ r.val / (((r.val + 2 : ℕ) : ℂ) * ((r.val + 3 : ℕ) : ℂ)))) * (Q1d : ℂ)) *
            ((((r.val + 2 : ℕ) : ℂ) * ((r.val + 3 : ℕ) : ℂ)) * (20 : ℂ) ^ r.val) := by
        calc (listGetD 0 p1Num1dList r.val : ℂ) * ((((r.val + 2 : ℕ) : ℂ) * ((r.val + 3 : ℕ) : ℂ)) * (20 : ℂ) ^ r.val)
            = (listGetD 0 p1Num1dList r.val : ℂ) * (((r.val + 2 : ℕ) : ℂ) * ((r.val + 3 : ℕ) : ℂ)) * (20 : ℂ) ^ r.val := by ring
          _ = -((Nat.choose 8 r.val : ℂ) * (13 : ℂ) ^ r.val * 11 * (-1 : ℂ) ^ r.val * (Q1d : ℂ)) := hsp1_c
          _ = -((Nat.choose 8 r.val : ℂ) * (((13 : ℂ) ^ r.val / (20 : ℂ) ^ r.val) * (20 : ℂ) ^ r.val) *
              (((11 : ℂ) * (-1 : ℂ) ^ r.val / (((r.val + 2 : ℕ) : ℂ) * ((r.val + 3 : ℕ) : ℂ))) *
                (((r.val + 2 : ℕ) : ℂ) * ((r.val + 3 : ℕ) : ℂ))) * (Q1d : ℂ)) := by
              rw [div_mul_cancel₀ _ h20, div_mul_cancel₀ _ hd2]
          _ = _ := by ring
      exact mul_right_cancel₀ (mul_ne_zero hd2 h20) hmul
    have hv_fun : v = (fun _ : Fin 1 => v 0) := funext fun i => by fin_cases i; rfl
    have hk_eq : kvarComboPolyVec 11 2 8 (13 / 20) (prependOne v) alpha10 r =
        listGetD 0 fcList r.val + (v 0 - B.center) * listGetD 0 f1List r.val := by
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
          ((listGetD 0 p0Num1dList r.val : ℂ) / (Q1d : ℂ)) +
          v 0 * ((listGetD 0 p1Num1dList r.val : ℂ) / (Q1d : ℂ)) := by
        rw [← hterm0, ← hterm1]; ring
      rw [hlin]
      have hp0_ofR : (listGetD 0 p0Num1dList r.val : ℂ) / (Q1d : ℂ) =
          (((listGetD 0 p0Num1dList r.val : ℝ) / (Q1d : ℝ)) : ℂ) := by
        rw [Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_intCast]
      have hp1_ofR : (listGetD 0 p1Num1dList r.val : ℂ) / (Q1d : ℂ) =
          (((listGetD 0 p1Num1dList r.val : ℝ) / (Q1d : ℝ)) : ℂ) := by
        rw [Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_intCast]
      have hf1_eq : listGetD 0 f1List r.val = (listGetD 0 p1Num1dList r.val : ℂ) / (Q1d : ℂ) := by
        dsimp only [f1List]
        rw [listGetD_makeCList Q1d p1Num1dList zeroList9 r.val (by simpa [p1Num1dList] using r.isLt) rfl,
          listGetD_zeroList9 r, hp1_ofR]
        apply Complex.ext <;> simp
      have hfc_eq : listGetD 0 fcList r.val =
          ((listGetD 0 p0Num1dList r.val : ℂ) / (Q1d : ℂ)) +
          B.center * ((listGetD 0 p1Num1dList r.val : ℂ) / (Q1d : ℂ)) := by
        dsimp only [fcList]
        rw [listGetD_makeCList (Q1d * vcDen) nFcRe nFcIm r.val (by rw [hnFcRe_len]; exact r.isLt)
          (by rw [hnFcRe_len, hnFcIm_len])]
        have hre_get : listGetD 0 nFcRe r.val =
            vcDen * listGetD 0 p0Num1dList r.val + vcReNum * listGetD 0 p1Num1dList r.val :=
          listGetD_linCombList vcDen vcReNum p0Num1dList p1Num1dList r.val (by simpa [p0Num1dList] using r.isLt) rfl
        have him_get : listGetD 0 nFcIm r.val = vcImNum * listGetD 0 p1Num1dList r.val :=
          listGetD_scaleIntList vcImNum p1Num1dList r.val (by simpa [p1Num1dList] using r.isLt)
        rw [hre_get, him_get, hcenter, hp0_ofR, hp1_ofR]
        apply Complex.ext
        · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            mul_zero, sub_zero, Int.cast_add, Int.cast_mul, div_mul_div_comm]
          rw [add_div, mul_comm (vcDen : ℝ) (listGetD 0 p0Num1dList r.val : ℝ),
            mul_div_mul_right _ _ hvcDen_r_ne, mul_comm (Q1d : ℝ) (vcDen : ℝ)]
        · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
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
  exact cert_disk_gt_one_linear_list
    (d := 8) (D := 10000) (Dmu := 200) (dmuPow := 2560000000000000000) (C2D := 10000) (Qfc := Q1d * vcDen) (Qp1 := Q1d)
    (c1Scaled := c1Scaled) (c2Num := c2Num) (m := 101 / 100) (γ := γ) (radHi := radHi)
    (by norm_num) (by norm_num) (by norm_num)
    (by rw [Int.cast_mul]; exact mul_pos hQ1d_pos hvcDen) hQ1d_pos
    (by norm_num) hγ hrad hmargin hc1 hc2
    nFcRe nFcIm p1Num1dList zeroList9 pList p1List1d sList musList gLast chain
    hchk herr p1List1d_err_ok (v 0 - B.center) hδ_le ζ hζ

private lemma rotQ_zero : rotQ 0 = 1 := rfl
private lemma rotQ_one : rotQ 1 = Complex.I := rfl

/-! #### The 6 Stage-1d Pure-Integer `List ZC` Certificates (`q0_0..q0_4`, `q1_0`) -/

-- Leaf `q0_0`: q = 0, r ∈ [699/1000, 1], t ∈ [0, 1/4]
private def q0_0_pList : List ZC :=
  [(39905, -3834), (-56086, 9967), (54870, -13606), (-38155, 11792), (18871, -6843),
   (-6509, 2669), (1492, -675), (-205, 100), (13, -7)]
private def q0_0_musList : List ZC :=
  [(41, 32), (42, 63), (13, 126), (61, 13), (42, -23), (52, -31), (36, -70), (-4, -133)]
private def q0_0_sList : List ZC :=
  [(10, 11), (-148, -157), (1018, 1035), (-4153, -3969), (11183, 9731),
   (-21010, -15574), (28837, 15575), (-30949, -7957), (20441, 0)]
private def q0_0_gLast : List ZC :=
  [(102156800000000000000000, -9815040000000000000000), (-143423142400000000000000, 25636313600000000000000), (140415738688000000000000, -34966580096000000000000), (-97558518865600000000000, 30442271853760000000000), (48182095429531200000000, -17733073355136000000000), (-16599750335512632000000, 6939590027671096000000), (3802085835906967000000, -1760866467210718000000), (-522179843978249135400, 261941780093326932200), (33095210723972650890, -18405786840239386770)]
private def q0_0_chain : List (List ZC) := [
  [(7981000, -766800), (-1758793, -1119766)],
  [(1596200000, -153360000), (-735269000, -694550600), (3324048, 157834131)],
  [(319240000000, -30672000000), (-187127760000, -338037640000), (-77290069000, 133239878000), (19843887882, -2470673751)],
  [(63848000000000, -6134400000000), (-57297928000000, -69886656000000), (-8437709760000, 49700932520000), (10415590199400, -7616996411200), (-1242595919565, -107259443655)],
  [(12769600000000000, -1226880000000000), (-14000110400000000, -12251182400000000), (2326364112000000, 11557573712000000), (1294380401840000, -3804905772560000), (-510783054830200, 538020535125600), (54655995825795, -24074809516485)],
  [(2553920000000000000, -245376000000000000), (-3426008000000000000, -1990581120000000000), (1573065217600000000, 2514572804800000000), (-220379638528000000, -1289857700064000000), (-51512312912360000, 345584999655280000), (20813281427435800, -48626304429564400), (-2095792687930305, 2946225965456865)],
  [(510784000000000000000, -49075200000000000000), (-759966400000000000000, -210508288000000000000), (577290009920000000000, 334754921280000000000), (-276726371875200000000, -238381595753600000000), (87921243409016000000, 100125302436400000000), (-18173850425537480000, -25772182777368160000), (2235404641095758200, 3796721852476197400), (-130787280816489570, -252769622911568490)],
  [(102156800000000000000000, -9815040000000000000000), (-143423142400000000000000, 25636313600000000000000), (140415738688000000000000, -34966580096000000000000), (-97558518865600000000000, 30442271853760000000000), (48182095429531200000000, -17733073355136000000000), (-16599750335512632000000, 6939590027671096000000), (3802085835906967000000, -1760866467210718000000), (-522179843978249135400, 261941780093326932200), (33095210723972650890, -18405786840239386770)]
]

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
    q0_0_pList q0_0_sList q0_0_musList q0_0_gLast q0_0_chain (by decide) (by decide)

-- Leaf `q0_1`: q = 0, r ∈ [699/1000, 1], t ∈ [1/4, 1/2]
private def q0_1_pList : List ZC :=
  [(43266, -10241), (-64825, 26625), (66798, -36344), (-48493, 31498), (24871, -18280),
   (-8849, 7129), (2083, -1802), (-292, 268), (19, -18)]
private def q0_1_musList : List ZC :=
  [(46, 23), (58, 21), (45, -34), (59, -22), (45, 64), (22, 129), (41, -75), (-4, -154)]
private def q0_1_sList : List ZC :=
  [(29, 19), (-421, -283), (2849, 1857), (-11364, -7118), (29600, 17421),
   (-52671, -27846), (65241, 27967), (-56794, -14687), (30380, 0)]
private def q0_1_gLast : List ZC :=
  [(110760960000000000000000, -26216960000000000000000), (-166495027200000000000000, 67481088000000000000000), (171907819840000000000000, -92398289024000000000000), (-125151204562240000000000, 80215863154240000000000), (64387862810540800000000, -46546640456955200000000), (-23003252695594560000000, 18119990103352704000000), (5443007272244815160000, -4566393320160524080000), (-767533636598621761400, 676396470947721690200), (50198266494064336370, -45174527577606849410)]
private def q0_1_chain : List (List ZC) := [
  [(8653200, -2048200), (-2225779, -524032)],
  [(1730640000, -409640000), (-990053600, -167728000), (118090510, 77135215)],
  [(346128000000, -81928000000), (-261961760000, 43729960000), (73873266000, -10687019400), (-7936670260, 543992665)],
  [(69225600000000, -16385600000000), (-71011488000000, 21194560000000), (29268337920000, -10480630240000), (-5710742319200, 2364544529600), (456295706710, -206702312955)],
  [(13845120000000000, -3277120000000000), (-18366128000000000, 545825600000000), (10405636384000000, 1494853984000000), (-3129984005600000, -928636360160000), (499573395600400, 217742542005800), (-33762254831070, -19901321146465)],
  [(2769024000000000000, -655424000000000000), (-4400566720000000000, -1604758720000000000), (2555593595200000000, 2656193145600000000), (-662084637632000000, -1560941153216000000), (48980236782640000, 467746445047080000), (10345722249325400, -73215568185872200), (-1824500821610445, 4793159938430260)],
  [(553804800000000000000, -131084800000000000000), (-944486528000000000000, -86402560000000000000), (811898858560000000000, 266991232640000000000), (-436410750849600000000, -229422629972800000000), (154012103990640000000, 107891528468872000000), (-35020028636754160000, -30147200125406720000), (4702092837395984600, 4736399452006217200), (-284682461696241255, -333357119096424035)],
  [(110760960000000000000000, -26216960000000000000000), (-166495027200000000000000, 67481088000000000000000), (171907819840000000000000, -92398289024000000000000), (-125151204562240000000000, 80215863154240000000000), (64387862810540800000000, -46546640456955200000000), (-23003252695594560000000, 18119990103352704000000), (5443007272244815160000, -4566393320160524080000), (-767533636598621761400, 676396470947721690200), (50198266494064336370, -45174527577606849410)]
]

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
    q0_1_pList q0_1_sList q0_1_musList q0_1_gLast q0_1_chain (by decide) (by decide)

-- Leaf `q0_2`: q = 0, r ∈ [699/1000, 1], t ∈ [1/2, 5/8]
private def q0_2_pList : List ZC :=
  [(46913, -13310), (-74306, 34605), (79739, -47236), (-59709, 40938), (31380, -23759),
   (-11387, 9266), (2725, -2342), (-388, 348), (25, -23)]
private def q0_2_musList : List ZC :=
  [(51, 8), (54, 31), (47, 64), (25, 131), (57, -13), (50, -39), (43, -75), (5, -161)]
private def q0_2_sList : List ZC :=
  [(37, 20), (-558, -301), (3769, 1996), (-15020, -7718), (39023, 19081),
   (-68988, -30882), (84155, 31518), (-70687, -16934), (37235, 0)]
private def q0_2_gLast : List ZC :=
  [(120097280000000000000000, -34073600000000000000000), (-190161612800000000000000, 88988441600000000000000), (203784359552000000000000, -121310802944000000000000), (-152273437041280000000000, 104936429162240000000000), (79831134062747200000000, -60835479500835200000000), (-28873811959782640000000, 23714726110619344000000), (6878714876492978080000, -5993571126607879840000), (-973737656520579490400, 890524839979134301600), (62305161962126906940, -58833955548038552960)]
private def q0_2_chain : List (List ZC) := [
  [(9382600, -2662000), (-2499043, 303506)],
  [(1876520000, -532400000), (-1088991000, -86411400), (144357008, 61081009)],
  [(375304000000, -106480000000), (-340068240000, -112356760000), (74523649000, 85972961600), (-2875594800, -12109655935)],
  [(75060800000000, -21296000000000), (-91345128000000, -68974176000000), (8687700240000, 64552450760000), (8824247784600, -14333853246000), (-1514475057485, 679444317175)],
  [(15012160000000000, -4259200000000000), (-22270643200000000, -11605172800000000), (7840876632000000, 15654531520000000), (430468783360000, -6433320239400000), (-619537043021200, 1067633719656800), (77492302153370, -58416501826280)],
  [(3002432000000000000, -851840000000000000), (-5038627840000000000, -1522600320000000000), (3134309225600000000, 2842609859200000000), (-916476804208000000, -1763596435232000000), (105468641564360000, 551981038452400000), (4837597515118800, -89226931025922800), (-1596371536443580, 5943024875295430)],
  [(600486400000000000000, -170368000000000000000), (-1072942144000000000000, -42708544000000000000), (957717866240000000000, 256096697600000000000), (-531266396982400000000, -239878319072000000000), (192771963536216000000, 117495094089856000000), (-44966209968173720000, -33670422741310760000), (6164728826505385600, 5388182822807676400), (-377082889580083310, -375277934870971990)],
  [(120097280000000000000000, -34073600000000000000000), (-190161612800000000000000, 88988441600000000000000), (203784359552000000000000, -121310802944000000000000), (-152273437041280000000000, 104936429162240000000000), (79831134062747200000000, -60835479500835200000000), (-28873811959782640000000, 23714726110619344000000), (6878714876492978080000, -5993571126607879840000), (-973737656520579490400, 890524839979134301600), (62305161962126906940, -58833955548038552960)]
]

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
    q0_2_pList q0_2_sList q0_2_musList q0_2_gLast q0_2_chain (by decide) (by decide)

-- Leaf `q0_3`: q = 0, r ∈ [699/1000, 1], t ∈ [5/8, 3/4]
private def q0_3_pList : List ZC :=
  [(49423, -14541), (-80833, 37808), (88649, -51607), (-67431, 44726), (35861, -25957),
   (-13135, 10123), (3167, -2559), (-453, 380), (29, -25)]
private def q0_3_musList : List ZC :=
  [(51, 4), (56, 33), (47, 65), (57, -9), (27, 133), (52, -39), (44, -75), (10, -163)]
private def q0_3_sList : List ZC :=
  [(42, 20), (-640, -305), (4324, 2030), (-17185, -7877), (44476, 19554),
   (-78167, -31788), (94416, 32602), (-77899, -17612), (40233, 0)]
private def q0_3_gLast : List ZC :=
  [(126522880000000000000000, -37224960000000000000000), (-208126988800000000000000, 96290265600000000000000), (229070577792000000000000, -131909650944000000000000), (-174731249579520000000000, 114418421616640000000000), (93123800924056000000000, -66454916382184000000000), (-34166989846621576000000, 25946811858153992000000), (8245147111622299360000, -6571929693858829520000), (-1178884328472324792400, 979123109163261466800), (75326785288207790064, -64741664307233399148)]
private def q0_3_chain : List (List ZC) := [
  [(9884600, -2908200), (-2578737, 543899)],
  [(1976920000, -581640000), (-1165255600, -54552800), (162357939, 54639977)],
  [(395384000000, -116328000000), (-363772960000, -112073280000), (83692669000, 89233591000), (-4079224628, -13121344954)],
  [(79076800000000, -23265600000000), (-94244528000000, -12225504000000), (38482252040000, 20960938520000), (-6389429377600, -6957349656800), (350607908382, 711203640726)],
  [(15815360000000000, -4653120000000000), (-24078304000000000, -12334144000000000), (8615060632000000, 17056798536000000), (470898142560000, -7075554792720000), (-682691329482800, 1179883276099600), (85123670690244, -65833350114408)],
  [(3163072000000000000, -930624000000000000), (-5456587840000000000, -1608067520000000000), (3456115550400000000, 3113681339200000000), (-1019018667256000000, -1966077117768000000), (114921667606400000, 622270532001200000), (6509235503270000, -101145562229890000), (-1858930221430776, 6743157362868732)],
  [(632614400000000000000, -186124800000000000000), (-1160695936000000000000, -43435648000000000000), (1051918039040000000000, 284247150720000000000), (-589398918108800000000, -271008736198400000000), (215276938713144000000, 134535099537832000000), (-50424996174117600000, -38989890783550800000), (6927724760811714800, 6287228873434156400), (-423943872472200756, -436118690573532408)],
  [(126522880000000000000000, -37224960000000000000000), (-208126988800000000000000, 96290265600000000000000), (229070577792000000000000, -131909650944000000000000), (-174731249579520000000000, 114418421616640000000000), (93123800924056000000000, -66454916382184000000000), (-34166989846621576000000, 25946811858153992000000), (8245147111622299360000, -6571929693858829520000), (-1178884328472324792400, 979123109163261466800), (75326785288207790064, -64741664307233399148)]
]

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
    q0_3_pList q0_3_sList q0_3_musList q0_3_gLast q0_3_chain (by decide) (by decide)

-- Leaf `q0_4`: q = 0, r ∈ [699/1000, 1], t ∈ [3/4, 1]
private def q0_4_pList : List ZC :=
  [(52933, -15436), (-89958, 40134), (101105, -54784), (-78226, 47479), (42126, -27555),
   (-15578, 10746), (3784, -2716), (-545, 404), (35, -27)]
private def q0_4_musList : List ZC :=
  [(51, -9), (59, 3), (53, 35), (48, 64), (28, 135), (54, -39), (45, -75), (15, -163)]
private def q0_4_sList : List ZC :=
  [(49, 20), (-742, -302), (4997, 2011), (-19793, -7834), (50984, 19534),
   (-88981, -31902), (106317, 32866), (-86109, -17821), (43427, 0)]
private def q0_4_gLast : List ZC :=
  [(135508480000000000000000, -39516160000000000000000), (-229491008000000000000000, 102945600000000000000000), (257525188800000000000000, -140512442880000000000000), (-198958783218240000000000, 121899366655680000000000), (106946908222188800000000, -70852161343193600000000), (-39470968366893664000000, 27672432910192608000000), (9573879404628996960000, -7001533388607697920000), (-1378561724848922580000, 1041666411573642780000), (88665402165034622400, -69567828140957716800)]
private def q0_4_chain : List (List ZC) := [
  [(10586600, -3087200), (-2560659, 1263633)],
  [(2117320000, -617440000), (-1146002800, 403111600), (154869780, -66872370)],
  [(423464000000, -123488000000), (-363028920000, 39240440000), (105821010400, 5370709200), (-10548631290, -1876206690)],
  [(84692800000000, -24697600000000), (-100835288000000, -13326184000000), (41100978400000, 22424451600000), (-6845409368400, -7405580045200), (386257073760, 765170323680)],
  [(16938560000000000, -4939520000000000), (-25872632000000000, -13407232000000000), (9244548904000000, 18470787352000000), (507391697120000, -7657632737840000), (-730830429034800, 1284520570735600), (92482795631520, -73569474020640)],
  [(3387712000000000000, -987904000000000000), (-5896567360000000000, -1754108480000000000), (3768913956800000000, 3409115350400000000), (-1118088008120000000, -2168411657320000000), (125082439324320000, 690204558178160000), (7865100035494800, -112580392356207600), (-2124861477297120, 7579580626743840)],
  [(677542400000000000000, -197580800000000000000), (-1257667712000000000000, -52287616000000000000), (1150686458560000000000, 318515399680000000000), (-648902380960000000000, -304423975472000000000), (237961322529264000000, 151762835606032000000), (-55821031625857440000, -44194100639934720000), (7664627629658880000, 7171916284040220000), (-472849780527417600, -500445739000756800)],
  [(135508480000000000000000, -39516160000000000000000), (-229491008000000000000000, 102945600000000000000000), (257525188800000000000000, -140512442880000000000000), (-198958783218240000000000, 121899366655680000000000), (106946908222188800000000, -70852161343193600000000), (-39470968366893664000000, 27672432910192608000000), (9573879404628996960000, -7001533388607697920000), (-1378561724848922580000, 1041666411573642780000), (88665402165034622400, -69567828140957716800)]
]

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
    q0_4_pList q0_4_sList q0_4_musList q0_4_gLast q0_4_chain (by decide) (by decide)

-- Leaf `q1_0`: q = 1, r ∈ [699/1000, 1], t ∈ [0, 1]
private def q1_0_pList : List ZC :=
  [(67459, -9344), (-127728, 24296), (152660, -33164), (-122907, 28742), (68057, -16681),
   (-25691, 6505), (6341, -1644), (-925, 244), (61, -16)]
private def q1_0_musList : List ZC :=
  [(53, -35), (60, -16), (53, 16), (56, 31), (50, 69), (31, 143), (49, -72), (29, -155)]
private def q1_0_sList : List ZC :=
  [(69, 11), (-1023, -175), (6780, 1200), (-26349, -4804), (66230, 12301),
   (-111918, -20575), (128108, 21555), (-98266, -11681), (46326, 0)]
private def q1_0_gLast : List ZC :=
  [(172695040000000000000000, -23920640000000000000000), (-326711590400000000000000, 61974848000000000000000), (390630513792000000000000, -84328341248000000000000), (-314780749400960000000000, 72628196060800000000000), (174577963871563200000000, -41866731100188800000000), (-66028871350382248000000, 16242271012989144000000), (16336018416490651520000, -4083967333140950800000), (-2390346209070931829200, 601862095332009387600), (158265811305042485880, -38922243780519511640)]
private def q1_0_chain : List (List ZC) := [
  [(13491800, -1868800), (-3248287, 2856297)],
  [(2698360000, -373760000), (-1429264600, 899256200), (149196468, -223350412)],
  [(539672000000, -74752000000), (-434846160000, 156486760000), (119978416600, -69462427400), (-11481019396, 9450428348)],
  [(107934400000000, -14950400000000), (-119508176000000, 18753632000000), (53198157840000, -9175513080000), (-11168330458200, 2060650689400), (935900364964, -173312386212)],
  [(21586880000000000, -2990080000000000), (-30329932800000000, -2949227200000000), (17909040976000000, 5473279928000000), (-5526684386160000, -2799767099080000), (887781493471400, 632919789903400), (-58753572896828, -55911505871916)],
  [(4317376000000000000, -598016000000000000), (-7162761280000000000, -3584076800000000000), (4100296622400000000, 5523262419200000000), (-877838117784000000, -3290617957152000000), (-51483180503200000, 1003692605273040000), (51235589079207200, -157755568227798800), (-6173984579882320, 10135017606275800)],
  [(863475200000000000000, -119603200000000000000), (-1601046528000000000000, -376661504000000000000), (1429088156800000000000, 764553434880000000000), (-774157052236800000000, -633542093158400000000), (269641924585720000000, 298774456474608000000), (-59496073919160640000, -84438840300169120000), (7613060131543896800, 13445988778120219600), (-427196023237623920, -941142752459041240)],
  [(172695040000000000000000, -23920640000000000000000), (-326711590400000000000000, 61974848000000000000000), (390630513792000000000000, -84328341248000000000000), (-314780749400960000000000, 72628196060800000000000), (174577963871563200000000, -41866731100188800000000), (-66028871350382248000000, 16242271012989144000000), (16336018416490651520000, -4083967333140950800000), (-2390346209070931829200, 601862095332009387600), (158265811305042485880, -38922243780519511640)]
]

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
    q1_0_pList q1_0_sList q1_0_musList q1_0_gLast q1_0_chain (by decide) (by decide)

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
