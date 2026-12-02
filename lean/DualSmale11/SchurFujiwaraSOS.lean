/-
  DualSmale11/SchurFujiwaraSOS.lean

  Self-contained, pure-kernel Lean 4.36.0 formalization of:
    1. **Gauss-Lucas Theorem on the Closed Unit Disk `‖z‖ ≤ 1`**:
       - `gauss_lucas_unitDisk`: if all roots of `P : ℂ[X]` lie in `‖z‖ ≤ 1`, so do all roots of `derivative P`.
       - `gauss_lucas_iter_unitDisk`: for every `d < P.natDegree`, `derivative^[d] P` is nonzero of degree
         `P.natDegree - d` with all roots in `‖z‖ ≤ 1`.
    2. **Exact Schur-Cohn-Fujiwara (Bézoutian) PSD Theorem (Arbitrary Degree `M`)**:
       - `schurFujiwaraPolyForm` and `schurFujiwaraForm`: exact lower-triangular Toeplitz Hermitian form
         `∑ i, (‖∑_{p ≤ i} b_{i-p} v_p‖² - ‖∑_{p ≤ i} conj(b_{M-i+p}) v_p‖²)`.
       - Purely algebraic one-step Cohn-Fujiwara factorization identity (`schurFujiwaraPolyForm_mul_X_sub_C`):
         `Φ_{M+1}((X - α) Q, v) = (1 - ‖α‖²) ‖(descPoly M Q * vecPoly v).coeff M‖² + Φ_M(Q, p ↦ v_p - conj α * v_{p+1})`.
       - `schurFujiwaraPolyForm_nonneg_of_roots_le_one` & `schurFujiwaraForm_nonneg_of_roots_le_one`:
         if all roots of `P` lie in `‖z‖ ≤ 1`, then `0 ≤ schurFujiwaraForm b v` for EVERY `v : Fin M → ℂ`!
    3. **Gauss-Lucas Derivative PSD Hierarchy on `D(0, R)^m`**:
       - `schurFujiwara_deriv_nonneg`: for every `z : Fin m → ℂ` with `∀ t, ‖z t‖ ≤ R` (`R > 0`),
         every derivative order `d < m`, and every `v : Fin (m - d) → ℂ`,
         `0 ≤ schurFujiwaraForm (derivCoeff m d (monicRootCoeffs m R z)) v`.
    4. **Master All-`(n, k)` Schur-Cohn-Fujiwara + Gauss-Lucas Quadratic SOS Closure Theorems**:
       - `kvar_schur_fujiwara_sos_exceeds_one`: pointwise pure-kernel Hermitian Cholesky/SOS closure
         for any `(n, k, m)` (`k + m = n - 1`), matching the SDP/SOS certificates of `sos_schur_n11.rs`!
       - `box_young_cauchy_lower_bound`: exact Young + Cauchy-Schwarz box quadratic lower bound
         `(1 - η) ‖x‖² - ((1 - η) / η) (K + 1) (∑ d_p² ‖D_p‖² + ρ₂²) ≤ ‖x + ∑ δ_p D_p + r₂‖²`.
       - `kvar_schur_fujiwara_sos_box_exceeds_one`: box-wide closure from ONE center SDP/Cholesky certificate!
-/

import DualSmale11.Defs
import DualSmale11.KVarGWS
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

open scoped BigOperators
open Polynomial Complex

namespace DualSmale11

/-! ### Part 1: Elementary Gauss-Lucas Theorem on `‖z‖ ≤ 1` -/

/-- For `‖ζ‖ ≤ 1` and `1 < ‖w‖`, we have `w - ζ ≠ 0` and `0 < (w / (w - ζ)).re`. -/
lemma re_div_sub_pos {w ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) (hw : 1 < ‖w‖) :
    0 < (w / (w - ζ)).re := by
  have hne : w - ζ ≠ 0 := by
    intro h
    have htri := norm_sub_norm_le w ζ
    rw [h, norm_zero] at htri
    linarith
  have hns_pos : 0 < Complex.normSq (w - ζ) := Complex.normSq_pos.mpr hne
  have hmul : (w / (w - ζ)) * (Complex.normSq (w - ζ) : ℂ) = w * starRingEnd ℂ (w - ζ) := by
    rw [← Complex.mul_conj, ← mul_assoc, div_mul_cancel₀ _ hne]
  have hre : (w / (w - ζ)).re * Complex.normSq (w - ζ) = (w * starRingEnd ℂ (w - ζ)).re := by
    have h := congrArg Complex.re hmul
    simpa [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using h
  have hnum_pos : 0 < (w * starRingEnd ℂ (w - ζ)).re := by
    have hexp : (w * starRingEnd ℂ (w - ζ)).re =
        (w.re ^ 2 + w.im ^ 2) - (w.re * ζ.re + w.im * ζ.im) := by
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
      ring
    have hw_sq : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hζ_sq : ζ.re ^ 2 + ζ.im ^ 2 = ‖ζ‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hcs : (w.re * ζ.re + w.im * ζ.im) ^ 2 ≤ ‖w‖ ^ 2 * ‖ζ‖ ^ 2 := by
      have hid : (w.re ^ 2 + w.im ^ 2) * (ζ.re ^ 2 + ζ.im ^ 2) -
          (w.re * ζ.re + w.im * ζ.im) ^ 2 = (w.re * ζ.im - w.im * ζ.re) ^ 2 := by ring
      rw [hw_sq, hζ_sq] at hid
      nlinarith [sq_nonneg (w.re * ζ.im - w.im * ζ.re)]
    have hdot_le : w.re * ζ.re + w.im * ζ.im ≤ ‖w‖ * ‖ζ‖ := by
      have hcs' : (w.re * ζ.re + w.im * ζ.im) ^ 2 ≤ (‖w‖ * ‖ζ‖) ^ 2 := by
        rw [mul_pow]; exact hcs
      nlinarith [hcs', mul_nonneg (norm_nonneg w) (norm_nonneg ζ)]
    have hstrict : ‖w‖ * ‖ζ‖ < ‖w‖ ^ 2 := by
      nlinarith [norm_nonneg w, norm_nonneg ζ]
    rw [hw_sq] at hexp
    linarith
  nlinarith

/-- Evaluation of the derivative of a factored polynomial `C c * ∏ (X - C a_i)` at a non-root `w`. -/
lemma eval_derivative_factored (w c : ℂ) (roots : Multiset ℂ)
    (hw_ne : ∀ a ∈ roots, w - a ≠ 0) :
    (derivative (C c * (roots.map (fun a => X - C a)).prod)).eval w =
      c * (roots.map (fun a => w - a)).prod * (roots.map (fun a => (w - a)⁻¹)).sum := by
  classical
  induction roots using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha_ne : w - a ≠ 0 := hw_ne a (Multiset.mem_cons_self a s)
    have hs_ne : ∀ b ∈ s, w - b ≠ 0 := fun b hb => hw_ne b (Multiset.mem_cons_of_mem hb)
    have h_ih := ih hs_ne
    set Q : ℂ[X] := C c * (s.map (fun b => X - C b)).prod
    have hPQ : C c * ((a ::ₘ s).map (fun b => X - C b)).prod = (X - C a) * Q := by
      simp [Q, Multiset.map_cons, Multiset.prod_cons]; ring
    have hQeval : Q.eval w = c * (s.map (fun b => w - b)).prod := by
      simp [Q, eval_mul, eval_C, Polynomial.eval_multiset_prod, Multiset.map_map]
    rw [hPQ, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
      eval_add, hQeval, eval_mul, eval_sub, eval_X, eval_C, h_ih,
      Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons]
    have hcancel : (w - a) * (w - a)⁻¹ = 1 := mul_inv_cancel₀ ha_ne
    calc
      c * (s.map (fun b => w - b)).prod +
          (w - a) * (c * (s.map (fun b => w - b)).prod * (s.map (fun b => (w - b)⁻¹)).sum)
        = c * (s.map (fun b => w - b)).prod * ((w - a) * (w - a)⁻¹) +
          (w - a) * (c * (s.map (fun b => w - b)).prod * (s.map (fun b => (w - b)⁻¹)).sum) := by
          rw [hcancel, mul_one]
      _ = c * ((w - a) * (s.map (fun b => w - b)).prod) *
          ((w - a)⁻¹ + (s.map (fun b => (w - b)⁻¹)).sum) := by ring

/-- Helper: a nonempty multiset of strictly positive reals has strictly positive sum. -/
private lemma multiset_sum_pos {s : Multiset ℝ} (hne : s ≠ 0) (hpos : ∀ x ∈ s, 0 < x) :
    0 < s.sum := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hne
  | cons a t ih =>
    rw [Multiset.sum_cons]
    have ha : 0 < a := hpos a (Multiset.mem_cons_self a t)
    by_cases ht : t = 0
    · subst ht; simpa using ha
    · have ht_pos : 0 < t.sum := ih ht (fun x hx => hpos x (Multiset.mem_cons_of_mem hx))
      linarith

/-- **Gauss-Lucas Theorem on the Closed Unit Disk `‖z‖ ≤ 1`**:
    If `P : ℂ[X]` has `1 ≤ P.natDegree` and every root of `P` lies in `‖z‖ ≤ 1`,
    then `derivative P` has no root outside `‖z‖ ≤ 1`. -/
theorem gauss_lucas_unitDisk {P : ℂ[X]} (hdeg : 1 ≤ P.natDegree)
    (hroots : ∀ a ∈ P.roots, ‖a‖ ≤ 1) :
    ∀ w : ℂ, 1 < ‖w‖ → (derivative P).eval w ≠ 0 := by
  intro w hw hzero
  have hP0 : P ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hdeg; omega
  have hsplit : P.Splits := IsAlgClosed.splits P
  have hcard : P.roots.card = P.natDegree := hsplit.natDegree_eq_card_roots.symm
  have hfac : C P.leadingCoeff * (P.roots.map fun a => X - C a).prod = P :=
    Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  have hw_ne : ∀ a ∈ P.roots, w - a ≠ 0 := by
    intro a ha hwa
    have htri := norm_sub_norm_le w a
    rw [hwa, norm_zero] at htri
    linarith [hroots a ha]
  have h_eval := eval_derivative_factored w P.leadingCoeff P.roots hw_ne
  rw [hfac] at h_eval
  rw [h_eval] at hzero
  have hprod_ne : (P.roots.map (fun a => w - a)).prod ≠ 0 := by
    intro hp
    rw [Multiset.prod_eq_zero_iff] at hp
    rcases Multiset.mem_map.mp hp with ⟨a, ha, hwa⟩
    exact hw_ne a ha hwa
  have hsum_zero : (P.roots.map (fun a => (w - a)⁻¹)).sum = 0 :=
    (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero hlc hprod_ne)
  have hw_sum : (P.roots.map (fun a => w / (w - a))).sum = 0 := by
    have hmul : ∀ s : Multiset ℂ, (s.map (fun a => w / (w - a))).sum =
        w * (s.map (fun a => (w - a)⁻¹)).sum := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons x t iht =>
        rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons,
          iht, div_eq_mul_inv, mul_add]
    rw [hmul, hsum_zero, mul_zero]
  have hre_zero : (P.roots.map (fun a => (w / (w - a)).re)).sum = 0 := by
    have hre_sum : ∀ s : Multiset ℂ, (s.map Complex.re).sum = s.sum.re := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons x t iht => simp [iht]
    have h1 : P.roots.map (fun a => (w / (w - a)).re) =
        (P.roots.map (fun a => w / (w - a))).map Complex.re := by
      rw [Multiset.map_map]; rfl
    rw [h1, hre_sum, hw_sum, Complex.zero_re]
  have hne_roots : P.roots ≠ 0 := by
    intro h0; rw [h0, Multiset.card_zero] at hcard; omega
  have hne_map : P.roots.map (fun a => (w / (w - a)).re) ≠ 0 := by
    intro h0; exact hne_roots (Multiset.map_eq_zero.mp h0)
  have hpos : 0 < (P.roots.map (fun a => (w / (w - a)).re)).sum := by
    apply multiset_sum_pos hne_map
    intro x hx
    rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩
    exact re_div_sub_pos (hroots a ha) hw
  linarith

/-- Degree and non-vanishing of `derivative Q` over `ℂ` when `1 ≤ Q.natDegree`. -/
lemma natDegree_derivative_complex {Q : ℂ[X]} (hdeg : 1 ≤ Q.natDegree) :
    derivative Q ≠ 0 ∧ (derivative Q).natDegree = Q.natDegree - 1 := by
  have hQ0 : Q ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hdeg; omega
  have hlc : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
  have hcoeff_ne : (derivative Q).coeff (Q.natDegree - 1) ≠ 0 := by
    rw [Polynomial.coeff_derivative]
    have hsub : Q.natDegree - 1 + 1 = Q.natDegree := by omega
    rw [hsub]
    have hnat_ne : ((Q.natDegree - 1 : ℕ) : ℂ) + 1 ≠ 0 := by
      have hne : ((Q.natDegree - 1 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simpa using hne
    exact mul_ne_zero hlc hnat_ne
  have hd_ne : derivative Q ≠ 0 := by
    intro h0; rw [h0, Polynomial.coeff_zero] at hcoeff_ne; exact hcoeff_ne rfl
  have hge : Q.natDegree - 1 ≤ (derivative Q).natDegree :=
    Polynomial.le_natDegree_of_ne_zero hcoeff_ne
  have hle : (derivative Q).natDegree ≤ Q.natDegree - 1 := Polynomial.natDegree_derivative_le Q
  exact ⟨hd_ne, le_antisymm hle hge⟩

/-- **Iterated Gauss-Lucas Theorem on `‖z‖ ≤ 1`**:
    For every `d < P.natDegree`, `derivative^[d] P` is nonzero of degree `P.natDegree - d`,
    and all its roots lie in `‖z‖ ≤ 1`. -/
theorem gauss_lucas_iter_unitDisk {P : ℂ[X]} (hroots : ∀ a ∈ P.roots, ‖a‖ ≤ 1) :
    ∀ d : ℕ, d < P.natDegree →
      derivative^[d] P ≠ 0 ∧
      (derivative^[d] P).natDegree = P.natDegree - d ∧
      ∀ a ∈ (derivative^[d] P).roots, ‖a‖ ≤ 1 := by
  intro d
  induction d with
  | zero =>
    intro h0
    have hP0 : P ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at h0; omega
    exact ⟨hP0, by simp, hroots⟩
  | succ d ih =>
    intro hd
    rcases ih (by omega) with ⟨_, hQd_deg, hQd_roots⟩
    rw [Function.iterate_succ_apply']
    have hQd_pos : 1 ≤ (derivative^[d] P).natDegree := by omega
    rcases natDegree_derivative_complex hQd_pos with ⟨hdQ_ne, hdQ_deg⟩
    refine ⟨hdQ_ne, by omega, ?_⟩
    intro a ha
    have ha_eval : (derivative (derivative^[d] P)).eval a = 0 := (Polynomial.mem_roots hdQ_ne).mp ha
    by_contra hgt
    push Not at hgt
    exact gauss_lucas_unitDisk hQd_pos hQd_roots a hgt ha_eval

/-! ### Part 2: Purely Algebraic Schur-Cohn-Fujiwara (Bézoutian) PSD Theorem -/

/-- Exact coefficient of a polynomial product `f * g` as a range sum `∑ p ≤ n, f_{n-p} * g_p`. -/
lemma coeff_mul_eq_sum_range (f g : ℂ[X]) (n : ℕ) :
    (f * g).coeff n = ∑ p ∈ Finset.range (n + 1), f.coeff (n - p) * g.coeff p := by
  rw [Polynomial.coeff_mul]
  symm
  refine Finset.sum_bij (fun p _ => (n - p, p)) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_range] at hp
    rw [Finset.mem_antidiagonal]
    omega
  · intro p₁ _ p₂ _ h
    exact (Prod.mk.inj h).2
  · intro x hx
    rw [Finset.mem_antidiagonal] at hx
    exact ⟨x.2, Finset.mem_range.mpr (by omega), Prod.ext (by omega) rfl⟩
  · intro p _; rfl

/-- Helper: coefficient of a finite sum of polynomials. -/
private lemma coeff_finset_sum_eq {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

/-- Descending-coefficient polynomial `∑_{r=0}^M P.coeff (M - r) * X^r` (formal degree `M`). -/
noncomputable def descPoly (M : ℕ) (P : ℂ[X]) : ℂ[X] :=
  ∑ r ∈ Finset.range (M + 1), C (P.coeff (M - r)) * X ^ r

/-- Conjugate ascending-coefficient polynomial `∑_{r=0}^M conj(P.coeff r) * X^r` (formal degree `M`). -/
noncomputable def conjPoly (M : ℕ) (P : ℂ[X]) : ℂ[X] :=
  ∑ r ∈ Finset.range (M + 1), C (starRingEnd ℂ (P.coeff r)) * X ^ r

lemma coeff_descPoly (M : ℕ) (P : ℂ[X]) (r : ℕ) :
    (descPoly M P).coeff r = if r ≤ M then P.coeff (M - r) else 0 := by
  unfold descPoly
  rw [coeff_finset_sum_eq]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hr : r ≤ M
  · rw [if_pos hr, Finset.sum_eq_single r]
    · simp
    · intro b _ hbr; rw [if_neg (Ne.symm hbr)]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [if_neg hr]
    apply Finset.sum_eq_zero
    intro b hb
    rw [Finset.mem_range] at hb
    rw [if_neg (by omega)]

lemma coeff_conjPoly (M : ℕ) (P : ℂ[X]) (r : ℕ) :
    (conjPoly M P).coeff r = if r ≤ M then starRingEnd ℂ (P.coeff r) else 0 := by
  unfold conjPoly
  rw [coeff_finset_sum_eq]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hr : r ≤ M
  · rw [if_pos hr, Finset.sum_eq_single r]
    · simp
    · intro b _ hbr; rw [if_neg (Ne.symm hbr)]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [if_neg hr]
    apply Finset.sum_eq_zero
    intro b hb
    rw [Finset.mem_range] at hb
    rw [if_neg (by omega)]

/-- Truncated `ℓ²` norm squared of the first `N` polynomial coefficients `i = 0..N-1`. -/
noncomputable def truncNormSq (N : ℕ) (F : ℂ[X]) : ℝ :=
  ∑ i ∈ Finset.range N, Complex.normSq (F.coeff i)

/-- Polynomial associated to a vector `v : Fin M → ℂ`. -/
noncomputable def vecPoly {M : ℕ} (v : Fin M → ℂ) : ℂ[X] :=
  ∑ p : Fin M, C (v p) * X ^ (p : ℕ)

lemma coeff_vecPoly {M : ℕ} (v : Fin M → ℂ) (k : ℕ) :
    (vecPoly v).coeff k = if h : k < M then v ⟨k, h⟩ else 0 := by
  unfold vecPoly
  rw [coeff_finset_sum_eq]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk : k < M
  · rw [dif_pos hk, Finset.sum_eq_single (⟨k, hk⟩ : Fin M)]
    · simp
    · intro b _ hbk
      have hval : (b : ℕ) ≠ k := fun h => hbk (Fin.ext h)
      rw [if_neg (Ne.symm hval)]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · rw [dif_neg hk]
    apply Finset.sum_eq_zero
    intro b _
    rw [if_neg (by omega)]

/-- Polynomial-level Schur-Cohn-Fujiwara quadratic form `Φ_M(P, v)`. -/
noncomputable def schurFujiwaraPolyForm (M : ℕ) (P : ℂ[X]) (v : Fin M → ℂ) : ℝ :=
  truncNormSq M (descPoly M P * vecPoly v) - truncNormSq M (conjPoly M P * vecPoly v)

/-- Explicit triangular-Toeplitz Schur-Cohn-Fujiwara quadratic form on descending coefficients
    `b : Fin (M + 1) → ℂ` and vector `v : Fin M → ℂ` (exact match with `sos_schur_n11.rs`!). -/
noncomputable def schurFujiwaraForm {M : ℕ} (b : Fin (M + 1) → ℂ) (v : Fin M → ℂ) : ℝ :=
  ∑ i : Fin M,
    (‖∑ p : Fin M, if h : p.val ≤ i.val then b ⟨i.val - p.val, by omega⟩ * v p else 0‖ ^ 2 -
     ‖∑ p : Fin M, if h : p.val ≤ i.val then starRingEnd ℂ (b ⟨M - i.val + p.val, by omega⟩) * v p else 0‖ ^ 2)

/-- Exact equivalence between the explicit Toeplitz sum `schurFujiwaraForm` and `schurFujiwaraPolyForm`. -/
theorem schurFujiwaraForm_eq_polyForm {M : ℕ} (P : ℂ[X]) (b : Fin (M + 1) → ℂ)
    (hb : ∀ r : Fin (M + 1), b r = P.coeff (M - r.val)) (v : Fin M → ℂ) :
    schurFujiwaraForm b v = schurFujiwaraPolyForm M P v := by
  unfold schurFujiwaraForm schurFujiwaraPolyForm truncNormSq
  rw [Finset.sum_sub_distrib, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  congr 1
  · apply Finset.sum_congr rfl; intro i _
    rw [Complex.normSq_eq_norm_sq, coeff_mul_eq_sum_range]
    have hsum_fin :
        (∑ p : Fin M, if h : p.val ≤ i.val then b ⟨i.val - p.val, by omega⟩ * v p else 0) =
        ∑ p ∈ Finset.range (i.val + 1), (descPoly M P).coeff (i.val - p) * (vecPoly v).coeff p := by
      have hsub_eq :
          (∑ p : Fin M, if h : p.val ≤ i.val then b ⟨i.val - p.val, by omega⟩ * v p else 0) =
          ∑ p ∈ Finset.univ.filter (fun p : Fin M => p.val ≤ i.val),
            if h : p.val ≤ i.val then b ⟨i.val - p.val, by omega⟩ * v p else 0 := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro p _ hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        rw [dif_neg hnot]
      rw [hsub_eq]
      have hiM : i.val < M := i.isLt
      symm
      refine Finset.sum_bij (fun p hp => (⟨p, by rw [Finset.mem_range] at hp; omega⟩ : Fin M)) ?_ ?_ ?_ ?_
      · intro p hp; rw [Finset.mem_range] at hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Nat.le_of_lt_succ hp
      · intro p₁ _ p₂ _ h; exact congrArg Fin.val h
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact ⟨p.val, Finset.mem_range.mpr (by omega), Fin.ext rfl⟩
      · intro p hp
        rw [Finset.mem_range] at hp
        have hle : i.val - p ≤ M := by omega
        have hlt : p < M := by omega
        have hpi : p ≤ i.val := by omega
        rw [dif_pos hpi, coeff_descPoly, if_pos hle, coeff_vecPoly, dif_pos hlt]
        have hbm : b ⟨i.val - p, by omega⟩ = P.coeff (M - (i.val - p)) := hb ⟨i.val - p, by omega⟩
        rw [hbm]
    exact congrArg (fun x : ℂ => ‖x‖ ^ 2) hsum_fin
  · apply Finset.sum_congr rfl; intro i _
    rw [Complex.normSq_eq_norm_sq, coeff_mul_eq_sum_range]
    have hsum_fin :
        (∑ p : Fin M, if h : p.val ≤ i.val then starRingEnd ℂ (b ⟨M - i.val + p.val, by omega⟩) * v p else 0) =
        ∑ p ∈ Finset.range (i.val + 1), (conjPoly M P).coeff (i.val - p) * (vecPoly v).coeff p := by
      have hsub_eq :
          (∑ p : Fin M, if h : p.val ≤ i.val then starRingEnd ℂ (b ⟨M - i.val + p.val, by omega⟩) * v p else 0) =
          ∑ p ∈ Finset.univ.filter (fun p : Fin M => p.val ≤ i.val),
            if h : p.val ≤ i.val then starRingEnd ℂ (b ⟨M - i.val + p.val, by omega⟩) * v p else 0 := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro p _ hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        rw [dif_neg hnot]
      rw [hsub_eq]
      have hiM : i.val < M := i.isLt
      symm
      refine Finset.sum_bij (fun p hp => (⟨p, by rw [Finset.mem_range] at hp; omega⟩ : Fin M)) ?_ ?_ ?_ ?_
      · intro p hp; rw [Finset.mem_range] at hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Nat.le_of_lt_succ hp
      · intro p₁ _ p₂ _ h; exact congrArg Fin.val h
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact ⟨p.val, Finset.mem_range.mpr (by omega), Fin.ext rfl⟩
      · intro p hp
        rw [Finset.mem_range] at hp
        have hle : i.val - p ≤ M := by omega
        have hlt : p < M := by omega
        have hpi : p ≤ i.val := by omega
        rw [dif_pos hpi, coeff_conjPoly, if_pos hle, coeff_vecPoly, dif_pos hlt]
        have hbm : b ⟨M - i.val + p, by omega⟩ = P.coeff (M - (M - i.val + p)) :=
          hb ⟨M - i.val + p, by omega⟩
        have hsub : M - (M - i.val + p) = i.val - p := by omega
        rw [hbm, hsub]
    exact congrArg (fun x : ℂ => ‖x‖ ^ 2) hsum_fin

/-- Helper: `Complex.normSq (x + y)` expanded via `(x * conj y).re`. -/
private lemma normSq_add_eq (x y : ℂ) :
    Complex.normSq (x + y) = Complex.normSq x + Complex.normSq y + 2 * (x * starRingEnd ℂ y).re := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  ring

/-- Helper: `descPoly (M + 1) ((X - C α) * Q) = (1 - C α * X) * descPoly M Q`. -/
lemma descPoly_mul_X_sub_C {M : ℕ} {Q : ℂ[X]} (hQ : ∀ r, M < r → Q.coeff r = 0) (α : ℂ) :
    descPoly (M + 1) ((X - C α) * Q) = (1 - C α * X) * descPoly M Q := by
  ext r
  rw [coeff_descPoly]
  have hL : ((X - C α) * Q).coeff = fun k =>
      (if k = 0 then 0 else Q.coeff (k - 1)) - α * Q.coeff k := by
    ext k
    rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    cases k with
    | zero => simp
    | succ k => simp
  have hR : ((1 - C α * X) * descPoly M Q).coeff r =
      (descPoly M Q).coeff r - α * (if r = 0 then 0 else (descPoly M Q).coeff (r - 1)) := by
    rw [sub_mul, one_mul, mul_assoc, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    cases r with
    | zero => simp
    | succ r => simp
  rw [hR]
  by_cases hr : r ≤ M + 1
  · rw [if_pos hr]
    have hcoeff := congrFun hL (M + 1 - r)
    rw [hcoeff]
    rcases r with _ | r
    · simp only [Nat.sub_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, coeff_descPoly, Nat.zero_le, mul_zero, sub_zero]
      rw [hQ (M + 1) (by omega), mul_zero, sub_zero]
    · by_cases hrM : r + 1 ≤ M
      · have hne : M + 1 - (r + 1) ≠ 0 := by omega
        have hsub1 : M + 1 - (r + 1) - 1 = M - (r + 1) := by omega
        have hsub2 : M + 1 - (r + 1) = M - r := by omega
        rw [if_neg hne, hsub1, hsub2, coeff_descPoly, if_pos hrM,
          if_neg (Nat.succ_ne_zero r), Nat.add_sub_cancel, coeff_descPoly, if_pos (by omega)]
      · have hreq : r = M := by omega
        subst hreq
        simp [coeff_descPoly]
  · rw [if_neg hr, coeff_descPoly, if_neg (by omega)]
    have hne : r ≠ 0 := by omega
    rw [if_neg hne, coeff_descPoly, if_neg (by omega)]
    ring

/-- Helper: `conjPoly (M + 1) ((X - C α) * Q) = (X - C (conj α)) * conjPoly M Q`. -/
lemma conjPoly_mul_X_sub_C {M : ℕ} {Q : ℂ[X]} (hQ : ∀ r, M < r → Q.coeff r = 0) (α : ℂ) :
    conjPoly (M + 1) ((X - C α) * Q) = (X - C (starRingEnd ℂ α)) * conjPoly M Q := by
  ext r
  rw [coeff_conjPoly]
  have hL : ((X - C α) * Q).coeff r =
      (if r = 0 then 0 else Q.coeff (r - 1)) - α * Q.coeff r := by
    rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    cases r with
    | zero => simp
    | succ r => simp
  have hR : ((X - C (starRingEnd ℂ α)) * conjPoly M Q).coeff r =
      (if r = 0 then 0 else (conjPoly M Q).coeff (r - 1)) -
        starRingEnd ℂ α * (conjPoly M Q).coeff r := by
    rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    cases r with
    | zero => simp
    | succ r => simp
  rw [hR]
  by_cases hr : r ≤ M + 1
  · rw [if_pos hr, hL, map_sub, map_mul]
    rcases r with _ | r
    · simp [coeff_conjPoly]
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        coeff_conjPoly, show r ≤ M by omega]
      by_cases hrM : r + 1 ≤ M
      · rw [if_pos hrM]
      · rw [if_neg hrM, hQ (r + 1) (by omega), map_zero, mul_zero]
  · rw [if_neg hr]
    have hne : r ≠ 0 := by omega
    rw [if_neg hne, coeff_conjPoly, if_neg (by omega), coeff_conjPoly, if_neg (by omega)]
    ring

/-- **Key Lemma 1 (1-Step Telescoping Identity)**:
    For ANY `M : ℕ`, `α : ℂ`, and `H : ℂ[X]`:
      `truncNormSq (M + 1) ((1 - C α * X) * H) - truncNormSq (M + 1) ((X - C (conj α)) * H)
        = (1 - Complex.normSq α) * Complex.normSq (H.coeff M)`. -/
lemma truncNormSq_one_sub_mul_sub_X_sub_conj (M : ℕ) (α : ℂ) (H : ℂ[X]) :
    truncNormSq (M + 1) ((1 - C α * X) * H) -
      truncNormSq (M + 1) ((X - C (starRingEnd ℂ α)) * H) =
      (1 - Complex.normSq α) * Complex.normSq (H.coeff M) := by
  unfold truncNormSq
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ i : ℕ,
      Complex.normSq (((1 - C α * X) * H).coeff i) -
        Complex.normSq (((X - C (starRingEnd ℂ α)) * H).coeff i) =
      (1 - Complex.normSq α) *
        (Complex.normSq (H.coeff i) - Complex.normSq (if i = 0 then 0 else H.coeff (i - 1))) := by
    intro i
    have h1 : ((1 - C α * X) * H).coeff i =
        H.coeff i - α * (if i = 0 then 0 else H.coeff (i - 1)) := by
      rw [sub_mul, one_mul, mul_assoc, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      cases i <;> simp
    have h2 : ((X - C (starRingEnd ℂ α)) * H).coeff i =
        (if i = 0 then 0 else H.coeff (i - 1)) - starRingEnd ℂ α * H.coeff i := by
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      cases i <;> simp
    rw [h1, h2]
    set x : ℂ := H.coeff i
    set y : ℂ := if i = 0 then 0 else H.coeff (i - 1)
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  have htele : ∀ N : ℕ,
      (∑ i ∈ Finset.range (N + 1),
        (Complex.normSq (H.coeff i) - Complex.normSq (if i = 0 then 0 else H.coeff (i - 1)))) =
      Complex.normSq (H.coeff N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      ring
  exact htele M

/-- **Key Lemma 2 (Constant-Shift Cancellation Identity)**:
    Adding a constant term `C c` to `X * W` cancels identically in the Bézoutian difference:
      `truncNormSq (M + 1) (descPoly M Q * (C c + X * W))
        - truncNormSq (M + 1) (conjPoly M Q * (C c + X * W))
        = truncNormSq M (descPoly M Q * W) - truncNormSq M (conjPoly M Q * W)`. -/
lemma truncNormSq_const_add_X_mul (M : ℕ) (Q : ℂ[X]) (c : ℂ) (W : ℂ[X]) :
    truncNormSq (M + 1) (descPoly M Q * (C c + X * W)) -
      truncNormSq (M + 1) (conjPoly M Q * (C c + X * W)) =
    truncNormSq M (descPoly M Q * W) - truncNormSq M (conjPoly M Q * W) := by
  have hexpand : ∀ (A : ℂ[X]),
      truncNormSq (M + 1) (A * (C c + X * W)) =
        truncNormSq (M + 1) (A * C c) + truncNormSq M (A * W) +
          2 * (∑ k ∈ Finset.range M,
            ((A.coeff (k + 1) * c) * starRingEnd ℂ ((A * W).coeff k))).re := by
    intro A
    unfold truncNormSq
    have hsplit : ∀ i : ℕ,
        Complex.normSq ((A * (C c + X * W)).coeff i) =
          Complex.normSq ((A * C c).coeff i) + Complex.normSq ((A * (X * W)).coeff i) +
            2 * ((A * C c).coeff i * starRingEnd ℂ ((A * (X * W)).coeff i)).re := by
      intro i
      rw [mul_add, Polynomial.coeff_add, normSq_add_eq]
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hshift : ∀ k : ℕ, (A * (X * W)).coeff (k + 1) = (A * W).coeff k := by
      intro k
      have hcomm : A * (X * W) = (A * W) * X := by ring
      rw [hcomm, Polynomial.coeff_mul_X]
    have hzero : (A * (X * W)).coeff 0 = 0 := by
      have hcomm : A * (X * W) = (A * W) * X := by ring
      rw [hcomm, Polynomial.coeff_mul_X_zero]
    have hB : (∑ i ∈ Finset.range (M + 1), Complex.normSq ((A * (X * W)).coeff i)) =
        ∑ k ∈ Finset.range M, Complex.normSq ((A * W).coeff k) := by
      rw [Finset.sum_range_succ', hzero, map_zero, add_zero]
      apply Finset.sum_congr rfl; intro k _; rw [hshift k]
    have hX : (∑ i ∈ Finset.range (M + 1),
          ((A * C c).coeff i * starRingEnd ℂ ((A * (X * W)).coeff i)).re) =
        (∑ k ∈ Finset.range M, ((A.coeff (k + 1) * c) * starRingEnd ℂ ((A * W).coeff k))).re := by
      rw [Finset.sum_range_succ', hzero]
      simp only [map_zero, mul_zero, Complex.zero_re, add_zero]
      rw [Complex.re_sum]
      apply Finset.sum_congr rfl; intro k _
      rw [hshift k, Polynomial.coeff_mul_C]
    rw [hB, hX]
  rw [hexpand (descPoly M Q), hexpand (conjPoly M Q)]
  -- 1. First terms cancel by index reversal `i ↦ M - i`:
  have hA_eq : truncNormSq (M + 1) (descPoly M Q * C c) =
      truncNormSq (M + 1) (conjPoly M Q * C c) := by
    unfold truncNormSq
    refine Finset.sum_bij (fun i _ => M - i) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
    · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_range] at hi₁ hi₂; omega
    · intro j hj; rw [Finset.mem_range] at hj; exact ⟨M - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [Polynomial.coeff_mul_C, Polynomial.coeff_mul_C,
        coeff_descPoly, if_pos (by omega), coeff_conjPoly, if_pos (by omega),
        map_mul, map_mul, Complex.normSq_conj]
  -- 2. Cross terms are literally EQUAL as complex numbers before taking `.re`!
  have hcross_eq :
      (∑ k ∈ Finset.range M,
        ((descPoly M Q).coeff (k + 1) * c) * starRingEnd ℂ ((descPoly M Q * W).coeff k)) =
      ∑ k ∈ Finset.range M,
        ((conjPoly M Q).coeff (k + 1) * c) * starRingEnd ℂ ((conjPoly M Q * W).coeff k) := by
    have hL :
        (∑ k ∈ Finset.range M,
          ((descPoly M Q).coeff (k + 1) * c) * starRingEnd ℂ ((descPoly M Q * W).coeff k)) =
        ∑ p ∈ Finset.range M, (c * starRingEnd ℂ (W.coeff p)) *
          ∑ k ∈ Finset.Ico p M, Q.coeff (M - (k + 1)) * starRingEnd ℂ (Q.coeff (M - (k - p))) := by
      have h1 :
          (∑ k ∈ Finset.range M,
            ((descPoly M Q).coeff (k + 1) * c) * starRingEnd ℂ ((descPoly M Q * W).coeff k)) =
          ∑ k ∈ Finset.range M, ∑ p ∈ Finset.range M,
            if p ≤ k then
              (c * starRingEnd ℂ (W.coeff p)) *
                (Q.coeff (M - (k + 1)) * starRingEnd ℂ (Q.coeff (M - (k - p))))
            else 0 := by
        apply Finset.sum_congr rfl; intro k hk
        rw [Finset.mem_range] at hk
        rw [coeff_descPoly, if_pos (by omega), coeff_mul_eq_sum_range, map_sum, Finset.mul_sum]
        rw [← Finset.sum_filter]
        have hfilt : (Finset.range M).filter (fun p => p ≤ k) = Finset.range (k + 1) := by
          ext p; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hfilt]
        apply Finset.sum_congr rfl; intro p hp
        rw [Finset.mem_range] at hp
        rw [map_mul, coeff_descPoly, if_pos (by omega)]
        ring
      rw [h1, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro p hp
      rw [Finset.mem_range] at hp
      rw [← Finset.sum_filter, Finset.mul_sum]
      have hfilt : (Finset.range M).filter (fun k => p ≤ k) = Finset.Ico p M := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hfilt]
    have hR :
        (∑ k ∈ Finset.range M,
          ((conjPoly M Q).coeff (k + 1) * c) * starRingEnd ℂ ((conjPoly M Q * W).coeff k)) =
        ∑ p ∈ Finset.range M, (c * starRingEnd ℂ (W.coeff p)) *
          ∑ k ∈ Finset.Ico p M, starRingEnd ℂ (Q.coeff (k + 1)) * Q.coeff (k - p) := by
      have h1 :
          (∑ k ∈ Finset.range M,
            ((conjPoly M Q).coeff (k + 1) * c) * starRingEnd ℂ ((conjPoly M Q * W).coeff k)) =
          ∑ k ∈ Finset.range M, ∑ p ∈ Finset.range M,
            if p ≤ k then
              (c * starRingEnd ℂ (W.coeff p)) *
                (starRingEnd ℂ (Q.coeff (k + 1)) * Q.coeff (k - p))
            else 0 := by
        apply Finset.sum_congr rfl; intro k hk
        rw [Finset.mem_range] at hk
        rw [coeff_conjPoly, if_pos (by omega), coeff_mul_eq_sum_range, map_sum, Finset.mul_sum]
        rw [← Finset.sum_filter]
        have hfilt : (Finset.range M).filter (fun p => p ≤ k) = Finset.range (k + 1) := by
          ext p; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hfilt]
        apply Finset.sum_congr rfl; intro p hp
        rw [Finset.mem_range] at hp
        rw [map_mul, coeff_conjPoly, if_pos (by omega), starRingEnd_self_apply]
        ring
      rw [h1, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro p hp
      rw [Finset.mem_range] at hp
      rw [← Finset.sum_filter, Finset.mul_sum]
      have hfilt : (Finset.range M).filter (fun k => p ≤ k) = Finset.Ico p M := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hfilt]
    rw [hL, hR]
    apply Finset.sum_congr rfl; intro p hp
    rw [Finset.mem_range] at hp
    congr 1
    refine Finset.sum_bij (fun k _ => M - 1 + p - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Ico] at hk₁ hk₂; omega
    · intro j hj; rw [Finset.mem_Ico] at hj
      exact ⟨M - 1 + p - j, Finset.mem_Ico.mpr (by omega), by omega⟩
    · intro k hk
      rw [Finset.mem_Ico] at hk
      have hs1 : M - (k + 1) = M - 1 + p - k - p := by omega
      have hs2 : M - (k - p) = M - 1 + p - k + 1 := by omega
      rw [hs1, hs2, mul_comm]
  rw [hA_eq, hcross_eq]
  ring

/-- Helper: adding a multiple of `X ^ N` does not change `truncNormSq N`. -/
private lemma truncNormSq_add_mul_X_pow (N : ℕ) (A U : ℂ[X]) (c_top : ℂ) :
    truncNormSq N (A * (U + C c_top * X ^ N)) = truncNormSq N (A * U) := by
  unfold truncNormSq
  apply Finset.sum_congr rfl; intro i hi
  rw [Finset.mem_range] at hi
  rw [mul_add, Polynomial.coeff_add]
  have hzero : (A * (C c_top * X ^ N)).coeff i = 0 := by
    have hcomm : A * (C c_top * X ^ N) = (A * C c_top) * X ^ N := by ring
    rw [hcomm, coeff_mul_eq_sum_range]
    apply Finset.sum_eq_zero; intro p hp
    rw [Finset.mem_range] at hp
    rw [Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
  rw [hzero, add_zero]

/-- **EXACT ONE-STEP COHN-FUJIWARA FACTORIZATION IDENTITY**:
    For every `M : ℕ`, polynomial `Q : ℂ[X]` of degree `≤ M`, root `α : ℂ`, and `v : Fin (M + 1) → ℂ`,
    letting `w : Fin M → ℂ := fun p => v p.castSucc - conj α * v p.succ`:
      `Φ_{M+1}((X - α) Q, v) = (1 - ‖α‖²) ‖(descPoly M Q * vecPoly v).coeff M‖² + Φ_M(Q, w)`. -/
theorem schurFujiwaraPolyForm_mul_X_sub_C {M : ℕ} {Q : ℂ[X]}
    (hQ : ∀ r, M < r → Q.coeff r = 0) (α : ℂ) (v : Fin (M + 1) → ℂ) :
    schurFujiwaraPolyForm (M + 1) ((X - C α) * Q) v =
      (1 - Complex.normSq α) * Complex.normSq ((descPoly M Q * vecPoly v).coeff M) +
        schurFujiwaraPolyForm M Q (fun p => v p.castSucc - starRingEnd ℂ α * v p.succ) := by
  set w : Fin M → ℂ := fun p => v p.castSucc - starRingEnd ℂ α * v p.succ
  unfold schurFujiwaraPolyForm
  rw [descPoly_mul_X_sub_C hQ α, conjPoly_mul_X_sub_C hQ α, mul_assoc, mul_assoc]
  have htele := truncNormSq_one_sub_mul_sub_X_sub_conj M α (descPoly M Q * vecPoly v)
  have hvec_id : (X - C (starRingEnd ℂ α)) * vecPoly v =
      C (-starRingEnd ℂ α * v 0) + X * vecPoly w + C (v (Fin.last M)) * X ^ (M + 1) := by
    ext r
    have hL : ((X - C (starRingEnd ℂ α)) * vecPoly v).coeff r =
        (if r = 0 then 0 else (vecPoly v).coeff (r - 1)) -
          starRingEnd ℂ α * (vecPoly v).coeff r := by
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      cases r <;> simp
    rw [hL, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rcases r with _ | r
    · simp [coeff_vecPoly]
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        Polynomial.coeff_C, Polynomial.coeff_X_mul, zero_add]
      by_cases hrM : r < M
      · have hne : r + 1 ≠ M + 1 := by omega
        rw [if_neg hne, mul_zero, add_zero, coeff_vecPoly, dif_pos (by omega),
          coeff_vecPoly, dif_pos (by omega), coeff_vecPoly, dif_pos hrM]
        rfl
      · by_cases hreq : r = M
        · subst hreq
          rw [if_pos rfl, mul_one, coeff_vecPoly, dif_pos (by omega),
            coeff_vecPoly, dif_neg (by omega), coeff_vecPoly, dif_neg (by omega)]
          simp [Fin.last]
        · have hne : r + 1 ≠ M + 1 := by omega
          rw [if_neg hne, mul_zero, add_zero, coeff_vecPoly, dif_neg (by omega),
            coeff_vecPoly, dif_neg (by omega), coeff_vecPoly, dif_neg (by omega)]
          ring
  have hshift := truncNormSq_const_add_X_mul M Q (-starRingEnd ℂ α * v 0) (vecPoly w)
  have hstep1 :
      truncNormSq (M + 1) ((X - C (starRingEnd ℂ α)) * (descPoly M Q * vecPoly v)) =
      truncNormSq (M + 1) (descPoly M Q * (C (-starRingEnd ℂ α * v 0) + X * vecPoly w)) := by
    have hcomm : (X - C (starRingEnd ℂ α)) * (descPoly M Q * vecPoly v) =
        descPoly M Q * ((X - C (starRingEnd ℂ α)) * vecPoly v) := by ring
    rw [hcomm, hvec_id, truncNormSq_add_mul_X_pow]
  have hstep2 :
      truncNormSq (M + 1) ((X - C (starRingEnd ℂ α)) * (conjPoly M Q * vecPoly v)) =
      truncNormSq (M + 1) (conjPoly M Q * (C (-starRingEnd ℂ α * v 0) + X * vecPoly w)) := by
    have hcomm : (X - C (starRingEnd ℂ α)) * (conjPoly M Q * vecPoly v) =
        conjPoly M Q * ((X - C (starRingEnd ℂ α)) * vecPoly v) := by ring
    rw [hcomm, hvec_id, truncNormSq_add_mul_X_pow]
  linarith

/-- Scaling property of `schurFujiwaraPolyForm`: multiplying `P` by `C c` multiplies `Φ_M` by `‖c‖²`. -/
lemma schurFujiwaraPolyForm_C_mul (M : ℕ) (c : ℂ) (P : ℂ[X]) (v : Fin M → ℂ) :
    schurFujiwaraPolyForm M (C c * P) v = Complex.normSq c * schurFujiwaraPolyForm M P v := by
  have hd : descPoly M (C c * P) = C c * descPoly M P := by
    ext r
    simp only [coeff_descPoly, Polynomial.coeff_C_mul]
    split_ifs <;> ring
  have hc : conjPoly M (C c * P) = C (starRingEnd ℂ c) * conjPoly M P := by
    ext r
    simp only [coeff_conjPoly, Polynomial.coeff_C_mul]
    split_ifs <;> simp [map_mul]
  have htr : ∀ (a : ℂ) (F : ℂ[X]),
      truncNormSq M (C a * F) = Complex.normSq a * truncNormSq M F := by
    intro a F
    unfold truncNormSq
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Polynomial.coeff_C_mul, map_mul]
  unfold schurFujiwaraPolyForm
  rw [hd, hc, mul_assoc, mul_assoc, htr c, htr (starRingEnd ℂ c), Complex.normSq_conj]
  ring

/-- Helper: `coeff r = 0` for `r > s.card` on `∏_{a ∈ s} (X - C a)`. -/
private lemma coeff_prod_X_sub_C_eq_zero_of_gt (s : Multiset ℂ) :
    ∀ r : ℕ, s.card < r → (s.map (fun a => X - C a)).prod.coeff r = 0 := by
  induction s using Multiset.induction_on with
  | empty =>
    intro r hr
    simp only [Multiset.card_zero] at hr
    simp only [Multiset.map_zero, Multiset.prod_zero, Polynomial.coeff_one, if_neg (by omega : r ≠ 0)]
  | cons a t ih =>
    intro r hr
    simp only [Multiset.card_cons] at hr
    rw [Multiset.map_cons, Multiset.prod_cons, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    rcases r with _ | r
    · omega
    · simp only [Polynomial.coeff_X_mul]
      rw [ih r (by omega), ih (r + 1) (by omega), mul_zero, sub_zero]

/-- **Schur-Cohn-Fujiwara PSD Theorem for Monic Products of Linear Factors**:
    If `∀ a ∈ s, ‖a‖ ≤ 1`, then `0 ≤ schurFujiwaraPolyForm s.card (∏_{a ∈ s} (X - C a)) v`. -/
lemma schurFujiwaraPolyForm_prod_nonneg (s : Multiset ℂ) (hs : ∀ a ∈ s, ‖a‖ ≤ 1) :
    ∀ v : Fin s.card → ℂ,
      0 ≤ schurFujiwaraPolyForm s.card (s.map (fun a => X - C a)).prod v := by
  induction s using Multiset.induction_on with
  | empty =>
    intro v
    simp [schurFujiwaraPolyForm, truncNormSq]
  | cons α t ih =>
    intro v
    have hα : ‖α‖ ≤ 1 := hs α (Multiset.mem_cons_self α t)
    have ht : ∀ a ∈ t, ‖a‖ ≤ 1 := fun a ha => hs a (Multiset.mem_cons_of_mem ha)
    have hcard : (α ::ₘ t).card = t.card + 1 := Multiset.card_cons α t
    have hcast : ∀ (n₁ n₂ : ℕ) (h : n₁ = n₂) (P : ℂ[X]) (u : Fin n₁ → ℂ),
        schurFujiwaraPolyForm n₁ P u = schurFujiwaraPolyForm n₂ P (fun i => u (i.cast h.symm)) := by
      intro n₁ n₂ h P u; subst h; rfl
    rw [hcast _ _ hcard, Multiset.map_cons, Multiset.prod_cons]
    set v' : Fin (t.card + 1) → ℂ := fun i => v (i.cast hcard.symm)
    rw [schurFujiwaraPolyForm_mul_X_sub_C (coeff_prod_X_sub_C_eq_zero_of_gt t) α v']
    have h1 : 0 ≤ 1 - Complex.normSq α := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg α]
    have h2 : 0 ≤ Complex.normSq ((descPoly t.card (t.map fun a => X - C a).prod * vecPoly v').coeff t.card) :=
      Complex.normSq_nonneg _
    have h3 : 0 ≤ schurFujiwaraPolyForm t.card (t.map fun a => X - C a).prod
        (fun p => v' p.castSucc - starRingEnd ℂ α * v' p.succ) := ih ht _
    nlinarith

/-- **ARBITRARY-DEGREE SCHUR-COHN-FUJIWARA PSD THEOREM (POLYNOMIAL FORM)**:
    For ANY nonzero polynomial `P : ℂ[X]` of degree `M` whose roots all lie in `‖z‖ ≤ 1`,
    and EVERY vector `v : Fin M → ℂ`, `0 ≤ schurFujiwaraPolyForm M P v`. -/
theorem schurFujiwaraPolyForm_nonneg_of_roots_le_one {M : ℕ} {P : ℂ[X]}
    (hP : P ≠ 0) (hdeg : P.natDegree = M) (hroots : ∀ a ∈ P.roots, ‖a‖ ≤ 1)
    (v : Fin M → ℂ) :
    0 ≤ schurFujiwaraPolyForm M P v := by
  have hsplit : P.Splits := IsAlgClosed.splits P
  have hcard : P.roots.card = M := by rw [← hdeg]; exact hsplit.natDegree_eq_card_roots.symm
  have hfac : C P.leadingCoeff * (P.roots.map fun a => X - C a).prod = P :=
    Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (by rw [hcard, hdeg])
  rw [← hfac, schurFujiwaraPolyForm_C_mul]
  have hcast : ∀ (n₁ n₂ : ℕ) (h : n₁ = n₂) (Q : ℂ[X]) (u : Fin n₁ → ℂ),
      schurFujiwaraPolyForm n₁ Q u = schurFujiwaraPolyForm n₂ Q (fun i => u (i.cast h.symm)) := by
    intro n₁ n₂ h Q u; subst h; rfl
  rw [hcast M P.roots.card hcard.symm]
  exact mul_nonneg (Complex.normSq_nonneg _) (schurFujiwaraPolyForm_prod_nonneg P.roots hroots _)

/-- **ARBITRARY-DEGREE SCHUR-COHN-FUJIWARA PSD THEOREM (TOEPLITZ FORM)**:
    If `P : ℂ[X]` is nonzero of degree `M` with all roots in `‖z‖ ≤ 1`, and `b : Fin (M + 1) → ℂ`
    is its descending coefficient vector `b r = P.coeff (M - r)`, then for EVERY `v : Fin M → ℂ`:
      `0 ≤ schurFujiwaraForm b v`. -/
theorem schurFujiwaraForm_nonneg_of_roots_le_one {M : ℕ} {P : ℂ[X]}
    (hP : P ≠ 0) (hdeg : P.natDegree = M) (hroots : ∀ a ∈ P.roots, ‖a‖ ≤ 1)
    (b : Fin (M + 1) → ℂ) (hb : ∀ r : Fin (M + 1), b r = P.coeff (M - r.val))
    (v : Fin M → ℂ) :
    0 ≤ schurFujiwaraForm b v := by
  rw [schurFujiwaraForm_eq_polyForm P b hb v]
  exact schurFujiwaraPolyForm_nonneg_of_roots_le_one hP hdeg hroots v

/-! ### Part 3: Gauss-Lucas Derivative PSD Hierarchy on `D(0, R)^m` -/

/-- Exact Vieta expansion of `∏ t : Fin m, (X - C (ζ t))` in terms of `elemSym m ζ`. -/
lemma prod_X_sub_C_coeff_eq_elemSym :
    ∀ (m : ℕ) (ζ : Fin m → ℂ) (r : ℕ), r ≤ m →
      (∏ t : Fin m, (X - C (ζ t))).coeff (m - r) = (-1 : ℂ) ^ r * elemSym m ζ r := by
  intro m
  induction m with
  | zero =>
    intro ζ r hr
    have hr0 : r = 0 := by omega
    subst hr0; simp [elemSym]
  | succ m ih =>
    intro ζ r hr
    rw [Fin.prod_univ_castSucc]
    set Q : ℂ[X] := ∏ t : Fin m, (X - C (ζ t.castSucc))
    have hQ_gt : ∀ k : ℕ, m < k → Q.coeff k = 0 := by
      have hdeg : Q.natDegree ≤ m := by
        calc Q.natDegree
            ≤ ∑ t : Fin m, (X - C (ζ t.castSucc)).natDegree := Polynomial.natDegree_prod_le _ _
          _ = ∑ _ : Fin m, 1 := by
              apply Finset.sum_congr rfl; intro t _; exact Polynomial.natDegree_X_sub_C _
          _ = m := by simp
      intro k hk
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hk)
    rw [mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_C]
    rcases r with _ | r
    · simp only [Nat.sub_zero, pow_zero, one_mul, elemSym_zero_right, Polynomial.coeff_mul_X]
      rw [hQ_gt (m + 1) (by omega), zero_mul, sub_zero]
      have h0 := ih (fun t => ζ t.castSucc) 0 (Nat.zero_le m)
      simpa [elemSym_zero_right] using h0
    · by_cases hrm : r + 1 ≤ m
      · have hsub : m + 1 - (r + 1) = (m - (r + 1)) + 1 := by omega
        have hsub2 : m + 1 - (r + 1) = m - r := by omega
        rw [hsub, Polynomial.coeff_mul_X, ← hsub, hsub2,
          ih (fun t => ζ t.castSucc) (r + 1) hrm, ih (fun t => ζ t.castSucc) r (by omega)]
        change (-1 : ℂ) ^ (r + 1) * elemSym m (fun t => ζ t.castSucc) (r + 1) -
            (-1 : ℂ) ^ r * elemSym m (fun t => ζ t.castSucc) r * ζ (Fin.last m) =
          (-1 : ℂ) ^ (r + 1) * (elemSym m (fun t => ζ t.castSucc) (r + 1) +
            ζ (Fin.last m) * elemSym m (fun t => ζ t.castSucc) r)
        ring
      · have hreq : r = m := by omega
        rw [hreq]
        simp only [Nat.sub_self, Polynomial.coeff_mul_X_zero, zero_sub]
        have hm := ih (fun t => ζ t.castSucc) m le_rfl
        rw [Nat.sub_self] at hm
        rw [hm]
        change -((-1 : ℂ) ^ m * elemSym m (fun t => ζ t.castSucc) m * ζ (Fin.last m)) =
          (-1 : ℂ) ^ (m + 1) * (elemSym m (fun t => ζ t.castSucc) (m + 1) +
            ζ (Fin.last m) * elemSym m (fun t => ζ t.castSucc) m)
        rw [elemSym_eq_zero_of_lt m _ (m + 1) (by omega)]
        ring

/-- Exact iterated derivative coefficient formula via binomial coefficients and factorials. -/
lemma coeff_iterate_derivative_mul_factorial (P : ℂ[X]) :
    ∀ d j : ℕ, (derivative^[d] P).coeff j =
      ((Nat.choose (j + d) d * Nat.factorial d : ℕ) : ℂ) * P.coeff (j + d) := by
  intro d
  induction d with
  | zero => intro j; simp
  | succ d ih =>
    intro j
    rw [Function.iterate_succ_apply', Polynomial.coeff_derivative, ih (j + 1)]
    have hidx : j + 1 + d = j + (d + 1) := by omega
    rw [hidx]
    have hnat : (j + 1) * (Nat.choose (j + (d + 1)) d * Nat.factorial d) =
        Nat.choose (j + (d + 1)) (d + 1) * Nat.factorial (d + 1) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (show d ≤ j + (d + 1) by omega)
      have h2 := Nat.choose_mul_factorial_mul_factorial (show d + 1 ≤ j + (d + 1) by omega)
      have hsub1 : j + (d + 1) - d = j + 1 := by omega
      have hsub2 : j + (d + 1) - (d + 1) = j := by omega
      rw [hsub1] at h1; rw [hsub2] at h2
      have hfac_j : Nat.factorial (j + 1) = (j + 1) * Nat.factorial j := Nat.factorial_succ j
      have hpos : 0 < Nat.factorial j := Nat.factorial_pos j
      have heq : (j + 1) * (Nat.choose (j + (d + 1)) d * Nat.factorial d) * Nat.factorial j =
          Nat.choose (j + (d + 1)) (d + 1) * Nat.factorial (d + 1) * Nat.factorial j := by
        calc (j + 1) * (Nat.choose (j + (d + 1)) d * Nat.factorial d) * Nat.factorial j
            = Nat.choose (j + (d + 1)) d * Nat.factorial d * ((j + 1) * Nat.factorial j) := by ring
          _ = Nat.choose (j + (d + 1)) d * Nat.factorial d * Nat.factorial (j + 1) := by rw [← hfac_j]
          _ = Nat.factorial (j + (d + 1)) := h1
          _ = Nat.choose (j + (d + 1)) (d + 1) * Nat.factorial (d + 1) * Nat.factorial j := h2.symm
      exact Nat.eq_of_mul_eq_mul_right hpos heq
    have hcast : ((j + 1 : ℕ) : ℂ) * ((Nat.choose (j + (d + 1)) d * Nat.factorial d : ℕ) : ℂ) =
        ((Nat.choose (j + (d + 1)) (d + 1) * Nat.factorial (d + 1) : ℕ) : ℂ) := by
      exact_mod_cast hnat
    calc ((Nat.choose (j + (d + 1)) d * Nat.factorial d : ℕ) : ℂ) * P.coeff (j + (d + 1)) * ((j : ℂ) + 1)
        = (((j + 1 : ℕ) : ℂ) * ((Nat.choose (j + (d + 1)) d * Nat.factorial d : ℕ) : ℂ)) * P.coeff (j + (d + 1)) := by
          push_cast; ring
      _ = ((Nat.choose (j + (d + 1)) (d + 1) * Nat.factorial (d + 1) : ℕ) : ℂ) * P.coeff (j + (d + 1)) := by rw [hcast]

/-- Monic root-polynomial descending coefficient vector `a_r = (-1)^r * e_r(z) / R^r`. -/
noncomputable def monicRootCoeffs (m : ℕ) (R : ℝ) (z : Fin m → ℂ) : Fin (m + 1) → ℂ :=
  fun r => (-1 : ℂ) ^ r.val * elemSym m z r.val / (R : ℂ) ^ r.val

/-- Normalized `d`-th Gauss-Lucas derivative descending coefficient vector (`M = m - d`):
    `b^{(d)}_r = (choose (m - r) d / choose m d) * a_r` (exact match with `sos_schur_n11.rs`!). -/
noncomputable def derivCoeff (m d : ℕ) (a : Fin (m + 1) → ℂ) : Fin (m - d + 1) → ℂ :=
  fun r => ((Nat.choose (m - r.val) d : ℂ) / (Nat.choose m d : ℂ)) * a ⟨r.val, by omega⟩

/-- **GAUSS-LUCAS + SCHUR-COHN-FUJIWARA DERIVATIVE PSD HIERARCHY**:
    For EVERY `m ≥ 1`, `R > 0`, `z : Fin m → ℂ` with `∀ t, ‖z t‖ ≤ R`, EVERY derivative order
    `d < m`, and EVERY test vector `v : Fin (m - d) → ℂ`:
      `0 ≤ schurFujiwaraForm (derivCoeff m d (monicRootCoeffs m R z)) v`. -/
theorem schurFujiwara_deriv_nonneg {m d : ℕ} (hd : d < m) {R : ℝ} (hR : 0 < R)
    (z : Fin m → ℂ) (hz : ∀ t : Fin m, ‖z t‖ ≤ R) (v : Fin (m - d) → ℂ) :
    0 ≤ schurFujiwaraForm (derivCoeff m d (monicRootCoeffs m R z)) v := by
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hR)
  set ζ : Fin m → ℂ := fun t => z t / (R : ℂ)
  set P : ℂ[X] := ∏ t : Fin m, (X - C (ζ t))
  have hP_monic : P.Monic := Polynomial.monic_prod_of_monic _ _ (fun t _ => Polynomial.monic_X_sub_C (ζ t))
  have hP_ne : P ≠ 0 := hP_monic.ne_zero
  have hP_deg : P.natDegree = m := by
    dsimp only [P]
    rw [Polynomial.natDegree_prod_of_monic (Finset.univ : Finset (Fin m))
      (fun t => X - C (ζ t)) (fun t _ => Polynomial.monic_X_sub_C (ζ t))]
    simp [Polynomial.natDegree_X_sub_C]
  have hP_roots : ∀ a ∈ P.roots, ‖a‖ ≤ 1 := by
    intro a ha
    have heval : P.eval a = 0 := (Polynomial.mem_roots hP_ne).mp ha
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at heval
    rcases heval with ⟨t, _, ht⟩
    simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at ht
    rw [ht]
    dsimp only [ζ]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR)]
    exact (div_le_one hR).mpr (hz t)
  rcases gauss_lucas_iter_unitDisk hP_roots d (by omega) with ⟨hPd_ne, hPd_deg, hPd_roots⟩
  rw [hP_deg] at hPd_deg
  set sc : ℂ := ((Nat.choose m d * Nat.factorial d : ℕ) : ℂ)
  have hsc_ne : sc ≠ 0 := by
    dsimp only [sc]
    exact Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.ne_of_gt (Nat.choose_pos (by omega)))
      (Nat.factorial_ne_zero d))
  set Q : ℂ[X] := C sc⁻¹ * derivative^[d] P
  have hQ_ne : Q ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr (inv_ne_zero hsc_ne)) hPd_ne
  have hQ_deg : Q.natDegree = m - d := by
    dsimp only [Q]
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hsc_ne), hPd_deg]
  have hQ_roots : ∀ a ∈ Q.roots, ‖a‖ ≤ 1 := by
    intro a ha
    have heval : Q.eval a = 0 := (Polynomial.mem_roots hQ_ne).mp ha
    dsimp only [Q] at heval
    rw [eval_mul, eval_C] at heval
    have hPd_eval : (derivative^[d] P).eval a = 0 :=
      (mul_eq_zero.mp heval).resolve_left (inv_ne_zero hsc_ne)
    exact hPd_roots a ((Polynomial.mem_roots hPd_ne).mpr hPd_eval)
  have hb_match : ∀ r : Fin (m - d + 1),
      derivCoeff m d (monicRootCoeffs m R z) r = Q.coeff (m - d - r.val) := by
    intro r
    dsimp only [Q, derivCoeff, monicRootCoeffs, sc]
    rw [Polynomial.coeff_C_mul, coeff_iterate_derivative_mul_factorial]
    have hidx : m - d - r.val + d = m - r.val := by omega
    rw [hidx, prod_X_sub_C_coeff_eq_elemSym m ζ r.val (by omega)]
    have hζ_elem : elemSym m ζ r.val = elemSym m z r.val / (R : ℂ) ^ r.val := by
      have hfun : ζ = fun t => z t * (R : ℂ)⁻¹ := by ext t; dsimp only [ζ]; rw [div_eq_mul_inv]
      rw [hfun, elemSym_mul_scale, inv_pow, div_eq_mul_inv]
    rw [hζ_elem]
    have hfac_ne : ((Nat.factorial d : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    have hch_ne : ((Nat.choose m d : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
    push_cast
    field_simp [hfac_ne, hch_ne, hR_ne]
  exact schurFujiwaraForm_nonneg_of_roots_le_one hQ_ne hQ_deg hQ_roots _ hb_match v

/-! ### Part 4: Master All-`(n, k)` Schur-Cohn-Fujiwara + Gauss-Lucas SOS Closure Theorems -/

/-- Exact affine row vector `B_{i, r}(n, k, R, u)` such that
    `n * Q_i(u ‖ z) = ∑ r : Fin (m + 1), B_{i, r}(u) * a_r(z)` where `a_r(z) = (-1)^r e_r(z) / R^r`. -/
noncomputable def kvarAffineRow (n k m : ℕ) (R : ℝ) (u : Fin k → ℂ) (i : Fin k) :
    Fin (m + 1) → ℂ :=
  fun r => (-1 : ℂ) ^ r.val * (R : ℂ) ^ r.val * kvarSlotCoeff n k u i r.val

/-- Exact affine representation of `n * Q_i(u ‖ z)` in monic-root coordinates `monicRootCoeffs m R z`. -/
theorem dualSmaleQuotient_append_eq_affine_dot {n k m : ℕ} (hn : 2 ≤ n) (hkm : k + m = n - 1)
    {R : ℝ} (hR : 0 < R) (u : Fin k → ℂ) (z : Fin m → ℂ) (i : Fin k) :
    (n : ℂ) * dualSmaleQuotient n (appendInvCrits hkm u z) ((Fin.castAdd m i).cast hkm) =
      ∑ r : Fin (m + 1), kvarAffineRow n k m R u i r * monicRootCoeffs m R z r := by
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hR)
  rw [dualSmaleQuotient_append_eq_symMultiaffine hn hkm u z i]
  unfold symMultiaffine kvarAffineRow monicRootCoeffs
  rw [Fin.sum_univ_eq_sum_range (fun r =>
    ((-1 : ℂ) ^ r * (R : ℂ) ^ r * kvarSlotCoeff n k u i r) *
      ((-1 : ℂ) ^ r * elemSym m z r / (R : ℂ) ^ r)) (m + 1)]
  apply Finset.sum_congr rfl; intro r _
  have hRp : (R : ℂ) ^ r ≠ 0 := pow_ne_zero r hR_ne
  have hm1 : (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = 1 := by
    rw [← mul_pow]; norm_num
  calc kvarSlotCoeff n k u i r * elemSym m z r
      = ((-1 : ℂ) ^ r * (-1 : ℂ) ^ r) * ((R : ℂ) ^ r / (R : ℂ) ^ r) *
          (kvarSlotCoeff n k u i r * elemSym m z r) := by rw [hm1, div_self hRp, one_mul, one_mul]
    _ = (-1 : ℂ) ^ r * (R : ℂ) ^ r * kvarSlotCoeff n k u i r *
          ((-1 : ℂ) ^ r * elemSym m z r / (R : ℂ) ^ r) := by ring

/-- **MASTER ALL-`(n, k)` SCHUR-COHN-FUJIWARA + GAUSS-LUCAS QUADRATIC SOS CLOSURE THEOREM**:
    Zero GWS phase cancellation! Given `k + m = n - 1` (`m ≥ 1`), `R > 0`, fixed `u : Fin k → ℂ`,
    free `z : Fin m → ℂ` (`‖z t‖ ≤ R`), convex slot weights `lam` (`lam i ≥ 0`, `∑ lam i = 1`),
    margin `c > 1`, PSD derivative Gram witnesses `(w d s ≥ 0, v d s)`, and a pure-kernel
    Hermitian Cholesky / SOS witness `F : Fin L → (Fin (m + 1) → ℂ) → ℂ`:
    if at `a = monicRootCoeffs m R z` (or universally for all `a : Fin (m + 1) → ℂ`)
      `∑_i lam_i ‖B_i(u) · a‖² - c ‖a_0‖² - ∑_d ∑_s w_{d,s} Φ_{m-d}(derivCoeff m d a, v_{d,s}) = ∑_q ‖F_q(a)‖²`,
    then `∃ j : Fin (n - 1), 1 < ‖n * Q_j(u ‖ z)‖`! -/
theorem kvar_schur_fujiwara_sos_exceeds_one {n k m L : ℕ} (hn : 2 ≤ n) (hkm : k + m = n - 1)
    {R c : ℝ} (hR : 0 < R) (hc : 1 < c)
    (u : Fin k → ℂ) (z : Fin m → ℂ) (hz : ∀ t : Fin m, ‖z t‖ ≤ R)
    (lam : Fin k → ℝ) (hlam_nn : ∀ i : Fin k, 0 ≤ lam i) (hlam_sum : ∑ i : Fin k, lam i = 1)
    (S : Fin m → ℕ)
    (w : (d : Fin m) → Fin (S d) → ℝ) (hw_nn : ∀ (d : Fin m) (s : Fin (S d)), 0 ≤ w d s)
    (v : (d : Fin m) → Fin (S d) → Fin (m - d.val) → ℂ)
    (F : Fin L → (Fin (m + 1) → ℂ) → ℂ)
    (hsos :
      (∑ i : Fin k, lam i * ‖∑ r : Fin (m + 1), kvarAffineRow n k m R u i r * monicRootCoeffs m R z r‖ ^ 2)
        - c * ‖monicRootCoeffs m R z 0‖ ^ 2
        - (∑ d : Fin m, ∑ s : Fin (S d), w d s * schurFujiwaraForm (derivCoeff m d.val (monicRootCoeffs m R z)) (v d s))
      = ∑ q : Fin L, ‖F q (monicRootCoeffs m R z)‖ ^ 2) :
    ∃ j : Fin (n - 1), 1 < ‖(n : ℂ) * dualSmaleQuotient n (appendInvCrits hkm u z) j‖ := by
  have ha0 : ‖monicRootCoeffs m R z 0‖ ^ 2 = 1 := by
    unfold monicRootCoeffs
    simp [elemSym_zero_right]
  have hderiv_nn :
      0 ≤ ∑ d : Fin m, ∑ s : Fin (S d),
        w d s * schurFujiwaraForm (derivCoeff m d.val (monicRootCoeffs m R z)) (v d s) := by
    apply Finset.sum_nonneg; intro d _
    apply Finset.sum_nonneg; intro s _
    exact mul_nonneg (hw_nn d s) (schurFujiwara_deriv_nonneg d.isLt hR z hz (v d s))
  have hF_nn : 0 ≤ ∑ q : Fin L, ‖F q (monicRootCoeffs m R z)‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have havg_gt : 1 < ∑ i : Fin k, lam i *
      ‖(n : ℂ) * dualSmaleQuotient n (appendInvCrits hkm u z) ((Fin.castAdd m i).cast hkm)‖ ^ 2 := by
    simp_rw [dualSmaleQuotient_append_eq_affine_dot hn hkm hR u z]
    rw [ha0, mul_one] at hsos
    linarith
  by_contra hall_le
  push Not at hall_le
  have havg_le :
      (∑ i : Fin k, lam i *
        ‖(n : ℂ) * dualSmaleQuotient n (appendInvCrits hkm u z) ((Fin.castAdd m i).cast hkm)‖ ^ 2) ≤ 1 := by
    calc (∑ i : Fin k, lam i *
            ‖(n : ℂ) * dualSmaleQuotient n (appendInvCrits hkm u z) ((Fin.castAdd m i).cast hkm)‖ ^ 2)
        ≤ ∑ i : Fin k, lam i * 1 := by
          apply Finset.sum_le_sum; intro i _
          have hi := hall_le ((Fin.castAdd m i).cast hkm)
          have hsq : ‖(n : ℂ) * dualSmaleQuotient n (appendInvCrits hkm u z) ((Fin.castAdd m i).cast hkm)‖ ^ 2 ≤ 1 := by
            nlinarith [norm_nonneg ((n : ℂ) * dualSmaleQuotient n (appendInvCrits hkm u z) ((Fin.castAdd m i).cast hkm))]
          exact mul_le_mul_of_nonneg_left hsq (hlam_nn i)
      _ = ∑ i : Fin k, lam i := by simp
      _ = 1 := hlam_sum
  linarith

/-- **EXACT YOUNG + CAUCHY-SCHWARZ BOX QUADRATIC LOWER BOUND** (matches `sos_schur_n11.rs` line 564!):
    For `0 < η < 1`, `x, r2 : ℂ`, `δ, D : Fin K → ℂ` with `‖δ p‖ ≤ d p` and `‖r2‖ ≤ ρ2`:
      `(1 - η) ‖x‖² - ((1 - η) / η) * (K + 1) * (∑ p, d_p² ‖D_p‖² + ρ₂²)
        ≤ ‖x + (∑ p, δ_p D_p) + r₂‖²`. -/
theorem box_young_cauchy_lower_bound {K : ℕ} {η ρ2 : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (x r2 : ℂ) (δ D : Fin K → ℂ) (d : Fin K → ℝ)
    (hδ : ∀ p : Fin K, ‖δ p‖ ≤ d p) (hr2 : ‖r2‖ ≤ ρ2) :
    (1 - η) * ‖x‖ ^ 2 - ((1 - η) / η) * ((K : ℝ) + 1) *
        ((∑ p : Fin K, d p ^ 2 * ‖D p‖ ^ 2) + ρ2 ^ 2) ≤
      ‖x + (∑ p : Fin K, δ p * D p) + r2‖ ^ 2 := by
  set y : ℂ := (∑ p : Fin K, δ p * D p) + r2
  have hxy_eq : x + (∑ p : Fin K, δ p * D p) + r2 = x + y := by dsimp only [y]; ring
  rw [hxy_eq]
  -- 1. Zero-sqrt Young identity: `η ‖x + y‖² - η(1 - η) ‖x‖² + (1 - η) ‖y‖² = ‖η x + y‖² ≥ 0`.
  have hyoung : (1 - η) * ‖x‖ ^ 2 - ((1 - η) / η) * ‖y‖ ^ 2 ≤ ‖x + y‖ ^ 2 := by
    have hid : η * ‖x + y‖ ^ 2 - η * (1 - η) * ‖x‖ ^ 2 + (1 - η) * ‖y‖ ^ 2 =
        ‖(η : ℂ) * x + y‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hnn : 0 ≤ η * ‖x + y‖ ^ 2 - η * (1 - η) * ‖x‖ ^ 2 + (1 - η) * ‖y‖ ^ 2 := by
      rw [hid]; exact sq_nonneg _
    have hmul : η * ((1 - η) * ‖x‖ ^ 2 - ((1 - η) / η) * ‖y‖ ^ 2) ≤ η * ‖x + y‖ ^ 2 := by
      have hsimp : η * ((1 - η) / η) = 1 - η := mul_div_cancel₀ (1 - η) (ne_of_gt hη0)
      nlinarith
    exact le_of_mul_le_mul_left hmul hη0
  -- 2. Cauchy-Schwarz on `K + 1` terms: `‖y‖² ≤ (K + 1) * (∑ d_p² ‖D_p‖² + ρ₂²)`.
  have hcs : ‖y‖ ^ 2 ≤ ((K : ℝ) + 1) * ((∑ p : Fin K, d p ^ 2 * ‖D p‖ ^ 2) + ρ2 ^ 2) := by
    let g : Fin (K + 1) → ℝ := fun idx =>
      if h : idx.val < K then ‖δ ⟨idx.val, h⟩ * D ⟨idx.val, h⟩‖ else ‖r2‖
    have hy_norm : ‖y‖ ≤ ∑ idx : Fin (K + 1), g idx := by
      rw [Fin.sum_univ_castSucc]
      have hcast_sum : (∑ p : Fin K, g p.castSucc) = ∑ p : Fin K, ‖δ p * D p‖ := by
        apply Finset.sum_congr rfl; intro p _; dsimp only [g]; simp [p.isLt]
      have hlast : g (Fin.last K) = ‖r2‖ := by dsimp only [g]; simp
      rw [hcast_sum, hlast]
      calc ‖(∑ p : Fin K, δ p * D p) + r2‖
          ≤ ‖∑ p : Fin K, δ p * D p‖ + ‖r2‖ := norm_add_le _ _
        _ ≤ (∑ p : Fin K, ‖δ p * D p‖) + ‖r2‖ := add_le_add (norm_sum_le _ _) le_rfl
    have hsq_sum : (∑ idx : Fin (K + 1), g idx) ^ 2 ≤
        ((K : ℝ) + 1) * ∑ idx : Fin (K + 1), (g idx) ^ 2 := by
      have hdiff_nn : 0 ≤ ∑ i : Fin (K + 1), ∑ j : Fin (K + 1), (g i - g j) ^ 2 :=
        Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      have hid : (∑ i : Fin (K + 1), ∑ j : Fin (K + 1), (g i - g j) ^ 2) =
          2 * (((K : ℝ) + 1) * (∑ i : Fin (K + 1), (g i) ^ 2) - (∑ i : Fin (K + 1), g i) ^ 2) := by
        have h1 : ∀ i : Fin (K + 1),
            (∑ j : Fin (K + 1), (g i - g j) ^ 2) =
            ((K : ℝ) + 1) * (g i) ^ 2 - 2 * g i * (∑ j : Fin (K + 1), g j) +
              ∑ j : Fin (K + 1), (g j) ^ 2 := by
          intro i
          have hexp : ∀ j : Fin (K + 1), (g i - g j) ^ 2 = (g i) ^ 2 - 2 * g i * g j + (g j) ^ 2 := by
            intro j; ring
          simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
          push_cast; ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
        push_cast; ring
      linarith
    have hsum_sq_le : (∑ idx : Fin (K + 1), (g idx) ^ 2) ≤
        (∑ p : Fin K, d p ^ 2 * ‖D p‖ ^ 2) + ρ2 ^ 2 := by
      rw [Fin.sum_univ_castSucc]
      have hcast_sq : (∑ p : Fin K, (g p.castSucc) ^ 2) = ∑ p : Fin K, ‖δ p‖ ^ 2 * ‖D p‖ ^ 2 := by
        apply Finset.sum_congr rfl; intro p _
        dsimp only [g]; simp only [Fin.val_castSucc, p.isLt, ↓reduceDIte, norm_mul, mul_pow]
      have hlast_sq : (g (Fin.last K)) ^ 2 = ‖r2‖ ^ 2 := by dsimp only [g]; simp
      rw [hcast_sq, hlast_sq]
      apply add_le_add
      · apply Finset.sum_le_sum; intro p _
        have hdp : ‖δ p‖ ^ 2 ≤ d p ^ 2 := by nlinarith [hδ p, norm_nonneg (δ p)]
        exact mul_le_mul_of_nonneg_right hdp (sq_nonneg _)
      · nlinarith [hr2, norm_nonneg r2]
    have h1 : ‖y‖ ^ 2 ≤ (∑ idx : Fin (K + 1), g idx) ^ 2 := by
      have hnn : 0 ≤ ∑ idx : Fin (K + 1), g idx := by
        apply Finset.sum_nonneg; intro idx _; dsimp only [g]; split_ifs <;> exact norm_nonneg _
      nlinarith [hy_norm, norm_nonneg y]
    have hK_nn : (0 : ℝ) ≤ (K : ℝ) + 1 := by positivity
    exact le_trans (le_trans h1 hsq_sum) (mul_le_mul_of_nonneg_left hsum_sq_le hK_nn)
  have hcoef_nn : 0 ≤ (1 - η) / η := div_nonneg (by linarith) (le_of_lt hη0)
  have hpen : ((1 - η) / η) * ‖y‖ ^ 2 ≤
      ((1 - η) / η) * (((K : ℝ) + 1) * ((∑ p : Fin K, d p ^ 2 * ‖D p‖ ^ 2) + ρ2 ^ 2)) :=
    mul_le_mul_of_nonneg_left hcs hcoef_nn
  linarith

/-- **SOC-OPTIMAL WEIGHTED YOUNG + CAUCHY-SCHWARZ BOX QUADRATIC LOWER BOUND**:
    For ANY positive per-variable weights `β : Fin (K + 1) → ℝ` with `η := ∑ idx, β idx < 1`
    and `θ := 1 - η`, eliminates the uniform `(K + 1)` factor and matches the Clarabel
    `SecondOrderConeT(3)` SOC-optimal box perturbation bound in `rust/src/schur_sos.rs` 1-to-1:
      `θ ‖x‖² - ∑ p, (θ / β p) d_p² ‖D_p‖² - (θ / β_last) ρ₂² ≤ ‖x + ∑ δ_p D_p + r₂‖²`. -/
theorem box_weighted_young_cauchy_lower_bound {K : ℕ}
    (β : Fin (K + 1) → ℝ) (hβ : ∀ idx : Fin (K + 1), 0 < β idx)
    (hβ_sum : ∑ idx : Fin (K + 1), β idx < 1)
    (x : ℂ) (D δ : Fin K → ℂ) (d : Fin K → ℝ) (hδ : ∀ p : Fin K, ‖δ p‖ ≤ d p)
    (r2 : ℂ) (ρ2 : ℝ) (hr2 : ‖r2‖ ≤ ρ2) :
    let θ : ℝ := 1 - ∑ idx : Fin (K + 1), β idx
    θ * ‖x‖ ^ 2 - (∑ p : Fin K, (θ / β p.castSucc) * d p ^ 2 * ‖D p‖ ^ 2) -
        (θ / β (Fin.last K)) * ρ2 ^ 2 ≤
      ‖x + (∑ p : Fin K, δ p * D p) + r2‖ ^ 2 := by
  set η : ℝ := ∑ idx : Fin (K + 1), β idx
  set θ : ℝ := 1 - η
  have hη0 : 0 < η := Finset.sum_pos (fun idx _ => hβ idx) ⟨0, Finset.mem_univ 0⟩
  have hθ0 : 0 < θ := by dsimp only [θ]; linarith
  set y : ℂ := (∑ p : Fin K, δ p * D p) + r2
  have hxy : x + (∑ p : Fin K, δ p * D p) + r2 = x + y := by dsimp only [y]; ring
  rw [hxy]
  -- 1. Zero-sqrt Young identity: `θ ‖x‖² - (θ / η) ‖y‖² ≤ ‖x + y‖²`
  have hyoung : θ * ‖x‖ ^ 2 - (θ / η) * ‖y‖ ^ 2 ≤ ‖x + y‖ ^ 2 := by
    have hid : η * ‖x + y‖ ^ 2 - η * θ * ‖x‖ ^ 2 + θ * ‖y‖ ^ 2 =
        ‖(η : ℂ) * x + y‖ ^ 2 := by
      dsimp only [θ]
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hnn : 0 ≤ η * ‖x + y‖ ^ 2 - η * θ * ‖x‖ ^ 2 + θ * ‖y‖ ^ 2 := by
      rw [hid]; exact sq_nonneg _
    have hmul : η * (θ * ‖x‖ ^ 2 - (θ / η) * ‖y‖ ^ 2) ≤ η * ‖x + y‖ ^ 2 := by
      have hsimp : η * (θ / η) = θ := mul_div_cancel₀ θ (ne_of_gt hη0)
      nlinarith
    exact le_of_mul_le_mul_left hmul hη0
  -- 2. Weighted Cauchy-Schwarz: `(∑ g_idx)² ≤ η * ∑ (g_idx² / β_idx)`
  let g : Fin (K + 1) → ℝ := fun idx =>
    if h : idx.val < K then ‖δ ⟨idx.val, h⟩ * D ⟨idx.val, h⟩‖ else ‖r2‖
  have hy_norm : ‖y‖ ≤ ∑ idx : Fin (K + 1), g idx := by
    rw [Fin.sum_univ_castSucc]
    have hcast_sum : (∑ p : Fin K, g p.castSucc) = ∑ p : Fin K, ‖δ p * D p‖ := by
      apply Finset.sum_congr rfl; intro p _; dsimp only [g]; simp [p.isLt]
    have hlast : g (Fin.last K) = ‖r2‖ := by dsimp only [g]; simp
    rw [hcast_sum, hlast]
    calc ‖(∑ p : Fin K, δ p * D p) + r2‖
        ≤ ‖∑ p : Fin K, δ p * D p‖ + ‖r2‖ := norm_add_le _ _
      _ ≤ (∑ p : Fin K, ‖δ p * D p‖) + ‖r2‖ := add_le_add (norm_sum_le _ _) le_rfl
  have hwcs : (∑ idx : Fin (K + 1), g idx) ^ 2 ≤
      η * ∑ idx : Fin (K + 1), (g idx) ^ 2 / β idx := by
    have hdiff_nn : 0 ≤ ∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
        β i * β j * (g i / β i - g j / β j) ^ 2 :=
      Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
        mul_nonneg (mul_nonneg (le_of_lt (hβ i)) (le_of_lt (hβ j))) (sq_nonneg _)))
    have hterm : ∀ i j : Fin (K + 1),
        β i * β j * (g i / β i - g j / β j) ^ 2 =
          β j * ((g i) ^ 2 / β i) - 2 * g i * g j + β i * ((g j) ^ 2 / β j) := by
      intro i j
      have hbi : β i ≠ 0 := ne_of_gt (hβ i)
      have hbj : β j ≠ 0 := ne_of_gt (hβ j)
      field_simp [hbi, hbj]
      ring
    have hid : (∑ i : Fin (K + 1), ∑ j : Fin (K + 1), β i * β j * (g i / β i - g j / β j) ^ 2) =
        2 * (η * (∑ idx : Fin (K + 1), (g idx) ^ 2 / β idx) - (∑ idx : Fin (K + 1), g idx) ^ 2) := by
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul, ← Finset.mul_sum]
      change η * (∑ i : Fin (K + 1), (g i) ^ 2 / β i) -
          (∑ i : Fin (K + 1), 2 * g i) * (∑ j : Fin (K + 1), g j) +
          η * (∑ j : Fin (K + 1), (g j) ^ 2 / β j) = _
      rw [← Finset.mul_sum]
      ring
    linarith
  have hy_sq : ‖y‖ ^ 2 ≤ η * ∑ idx : Fin (K + 1), (g idx) ^ 2 / β idx := by
    have hgnn : 0 ≤ ∑ idx : Fin (K + 1), g idx := by
      apply Finset.sum_nonneg; intro idx _; dsimp only [g]; split_ifs <;> exact norm_nonneg _
    have h1 : ‖y‖ ^ 2 ≤ (∑ idx : Fin (K + 1), g idx) ^ 2 := by nlinarith [hy_norm, norm_nonneg y]
    exact le_trans h1 hwcs
  have hsum_le :
      (∑ idx : Fin (K + 1), (g idx) ^ 2 / β idx) ≤
        (∑ p : Fin K, d p ^ 2 * ‖D p‖ ^ 2 / β p.castSucc) + ρ2 ^ 2 / β (Fin.last K) := by
    rw [Fin.sum_univ_castSucc]
    apply add_le_add
    · apply Finset.sum_le_sum; intro p _
      have hgp : (g p.castSucc) ^ 2 = ‖δ p‖ ^ 2 * ‖D p‖ ^ 2 := by
        dsimp only [g]; simp only [Fin.val_castSucc, p.isLt, ↓reduceDIte, norm_mul, mul_pow]
      rw [hgp]
      have hdp : ‖δ p‖ ^ 2 ≤ d p ^ 2 := by nlinarith [hδ p, norm_nonneg (δ p)]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hdp (sq_nonneg _))
        (le_of_lt (hβ p.castSucc))
    · have hgl : (g (Fin.last K)) ^ 2 = ‖r2‖ ^ 2 := by dsimp only [g]; simp
      rw [hgl]
      exact div_le_div_of_nonneg_right (by nlinarith [hr2, norm_nonneg r2]) (le_of_lt (hβ (Fin.last K)))
  have hpen : (θ / η) * ‖y‖ ^ 2 ≤
      (∑ p : Fin K, (θ / β p.castSucc) * d p ^ 2 * ‖D p‖ ^ 2) + (θ / β (Fin.last K)) * ρ2 ^ 2 := by
    have h1 : (θ / η) * ‖y‖ ^ 2 ≤ (θ / η) * (η * ∑ idx : Fin (K + 1), (g idx) ^ 2 / β idx) :=
      mul_le_mul_of_nonneg_left hy_sq (div_nonneg (le_of_lt hθ0) (le_of_lt hη0))
    have h2 : (θ / η) * (η * ∑ idx : Fin (K + 1), (g idx) ^ 2 / β idx) =
        θ * ∑ idx : Fin (K + 1), (g idx) ^ 2 / β idx := by
      field_simp [ne_of_gt hη0]
    have h3 : θ * (∑ idx : Fin (K + 1), (g idx) ^ 2 / β idx) ≤
        θ * ((∑ p : Fin K, d p ^ 2 * ‖D p‖ ^ 2 / β p.castSucc) + ρ2 ^ 2 / β (Fin.last K)) :=
      mul_le_mul_of_nonneg_left hsum_le (le_of_lt hθ0)
    have h4 : θ * ((∑ p : Fin K, d p ^ 2 * ‖D p‖ ^ 2 / β p.castSucc) + ρ2 ^ 2 / β (Fin.last K)) =
        (∑ p : Fin K, (θ / β p.castSucc) * d p ^ 2 * ‖D p‖ ^ 2) + (θ / β (Fin.last K)) * ρ2 ^ 2 := by
      rw [mul_add, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl; intro p _; ring
      · ring
    linarith
  linarith

/-- **BOX-WIDE SCHUR-COHN-FUJIWARA + GAUSS-LUCAS SOS CLOSURE THEOREM**:
    Closes an ENTIRE parameter box of `u : Fin k → ℂ` using ONE single center SDP/Cholesky
    certificate `M_box(a)` such that `M_box(a) ≤ ∑ i, lam i * ‖B_i(u) · a‖²` for every `u` in the box! -/
theorem kvar_schur_fujiwara_sos_box_exceeds_one {n k m L : ℕ} (hn : 2 ≤ n) (hkm : k + m = n - 1)
    {R c : ℝ} (hR : 0 < R) (hc : 1 < c)
    (u : Fin k → ℂ) (z : Fin m → ℂ) (hz : ∀ t : Fin m, ‖z t‖ ≤ R)
    (lam : Fin k → ℝ) (hlam_nn : ∀ i : Fin k, 0 ≤ lam i) (hlam_sum : ∑ i : Fin k, lam i = 1)
    (M_box : (Fin (m + 1) → ℂ) → ℝ)
    (hbox_le : ∀ a : Fin (m + 1) → ℂ,
      M_box a ≤ ∑ i : Fin k, lam i * ‖∑ r : Fin (m + 1), kvarAffineRow n k m R u i r * a r‖ ^ 2)
    (S : Fin m → ℕ)
    (w : (d : Fin m) → Fin (S d) → ℝ) (hw_nn : ∀ (d : Fin m) (s : Fin (S d)), 0 ≤ w d s)
    (v : (d : Fin m) → Fin (S d) → Fin (m - d.val) → ℂ)
    (F : Fin L → (Fin (m + 1) → ℂ) → ℂ)
    (hsos_box : ∀ a : Fin (m + 1) → ℂ,
      M_box a - c * ‖a 0‖ ^ 2
        - (∑ d : Fin m, ∑ s : Fin (S d), w d s * schurFujiwaraForm (derivCoeff m d.val a) (v d s))
      = ∑ q : Fin L, ‖F q a‖ ^ 2) :
    ∃ j : Fin (n - 1), 1 < ‖(n : ℂ) * dualSmaleQuotient n (appendInvCrits hkm u z) j‖ := by
  set a : Fin (m + 1) → ℂ := monicRootCoeffs m R z
  have ha0 : ‖a 0‖ ^ 2 = 1 := by
    dsimp only [a, monicRootCoeffs]
    simp [elemSym_zero_right]
  have hderiv_nn :
      0 ≤ ∑ d : Fin m, ∑ s : Fin (S d),
        w d s * schurFujiwaraForm (derivCoeff m d.val a) (v d s) := by
    apply Finset.sum_nonneg; intro d _
    apply Finset.sum_nonneg; intro s _
    exact mul_nonneg (hw_nn d s) (schurFujiwara_deriv_nonneg d.isLt hR z hz (v d s))
  have hF_nn : 0 ≤ ∑ q : Fin L, ‖F q a‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hM_ge : c ≤ M_box a := by
    have h := hsos_box a
    rw [ha0, mul_one] at h
    linarith
  have havg_gt : 1 < ∑ i : Fin k, lam i *
      ‖(n : ℂ) * dualSmaleQuotient n (appendInvCrits hkm u z) ((Fin.castAdd m i).cast hkm)‖ ^ 2 := by
    simp_rw [dualSmaleQuotient_append_eq_affine_dot hn hkm hR u z]
    linarith [hbox_le a]
  by_contra hall_le
  push Not at hall_le
  have havg_le :
      (∑ i : Fin k, lam i *
        ‖(n : ℂ) * dualSmaleQuotient n (appendInvCrits hkm u z) ((Fin.castAdd m i).cast hkm)‖ ^ 2) ≤ 1 := by
    calc (∑ i : Fin k, lam i *
            ‖(n : ℂ) * dualSmaleQuotient n (appendInvCrits hkm u z) ((Fin.castAdd m i).cast hkm)‖ ^ 2)
        ≤ ∑ i : Fin k, lam i * 1 := by
          apply Finset.sum_le_sum; intro i _
          have hi := hall_le ((Fin.castAdd m i).cast hkm)
          have hsq : ‖(n : ℂ) * dualSmaleQuotient n (appendInvCrits hkm u z) ((Fin.castAdd m i).cast hkm)‖ ^ 2 ≤ 1 := by
            nlinarith [norm_nonneg ((n : ℂ) * dualSmaleQuotient n (appendInvCrits hkm u z) ((Fin.castAdd m i).cast hkm))]
          exact mul_le_mul_of_nonneg_left hsq (hlam_nn i)
      _ = ∑ i : Fin k, lam i := by simp
      _ = 1 := hlam_sum
  linarith

/-! ### Part 5: Exterior & Unit-Circle Laguerre Polar Derivative PSD Hierarchy (`‖ζ‖ ≥ 1`) -/

/-- Exact algebraic half-plane identity for the exterior/unit-circle Laguerre polar derivative:
    if `‖a‖ ≤ 1`, `1 ≤ ‖ζ‖`, `1 < ‖z‖`, and `a ≠ ζ`, then
    `0 < ((z * conj ζ - 1) * ((a - ζ) / (a - z))).re`. -/
lemma polarDeriv_re_pos_of_norm_gt {a ζ z : ℂ} (ha : ‖a‖ ≤ 1) (hζ : 1 ≤ ‖ζ‖) (hz : 1 < ‖z‖)
    (haζ : a ≠ ζ) :
    0 < ((z * starRingEnd ℂ ζ - 1) * ((a - ζ) / (a - z))).re := by
  have haz : a - z ≠ 0 := by
    intro h
    have h1 : a = z := sub_eq_zero.mp h
    rw [h1] at ha
    linarith
  set u : ℂ := (a - ζ) / (a - z)
  have hu1 : u - 1 = (z - ζ) / (a - z) := by
    dsimp [u]; field_simp [haz]; ring
  have huz : u * z - ζ = a * ((z - ζ) / (a - z)) := by
    dsimp [u]; field_simp [haz]; ring
  have h_ns : Complex.normSq (u - 1) - Complex.normSq (u * z - ζ) =
      (1 - Complex.normSq a) * Complex.normSq ((z - ζ) / (a - z)) := by
    rw [huz, hu1, map_mul]; ring
  have h_exp : Complex.normSq (u - 1) - Complex.normSq (u * z - ζ) =
      2 * ((z * starRingEnd ℂ ζ - 1) * u).re -
      (Complex.normSq z - 1) * Complex.normSq u - (Complex.normSq ζ - 1) := by
    simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im]
    ring
  have ha2 : Complex.normSq a ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg a]
  have hζ2 : 1 ≤ Complex.normSq ζ := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg ζ]
  have hz2 : 1 < Complex.normSq z := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  have hu_pos : 0 < Complex.normSq u :=
    Complex.normSq_pos.mpr (div_ne_zero (sub_ne_zero.mpr haζ) haz)
  have hfrac_nn : 0 ≤ Complex.normSq ((z - ζ) / (a - z)) := Complex.normSq_nonneg _
  nlinarith

/-- Exact coefficient formula for `polarDeriv m ζ P`. -/
lemma polarDeriv_coeff (m : ℕ) (ζ : ℂ) (P : ℂ[X]) (k : ℕ) :
    (polarDeriv m ζ P).coeff k =
      ((m : ℂ) - (k : ℂ)) * P.coeff k + ζ * (((k : ℂ) + 1) * P.coeff (k + 1)) := by
  have hrew : polarDeriv m ζ P =
      C (m : ℂ) * P + C ζ * derivative P - derivative P * X := by
    unfold polarDeriv; ring
  rw [hrew, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_C_mul, Polynomial.coeff_derivative]
  cases k with
  | zero =>
    simp only [Nat.cast_zero, sub_zero, Polynomial.coeff_mul_X_zero, zero_add]
    ring
  | succ j =>
    rw [Polynomial.coeff_mul_X, Polynomial.coeff_derivative]
    push_cast
    ring

/-- Monic product `∏_{a ∈ s} (X - C a)` has leading coefficient `1` at degree `s.card`. -/
private lemma coeff_prod_X_sub_C_card (s : Multiset ℂ) :
    ((s.map (fun a => X - C a)).prod).coeff s.card = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    set Q : ℂ[X] := (t.map (fun b => X - C b)).prod
    have hQgt : Q.coeff (t.card + 1) = 0 :=
      coeff_prod_X_sub_C_eq_zero_of_gt t (t.card + 1) (by omega)
    have hmul : ((a ::ₘ t).map (fun b => X - C b)).prod = Q * X - Q * C a := by
      simp only [Multiset.map_cons, Multiset.prod_cons, Q]; ring
    rw [hmul, Multiset.card_cons, Polynomial.coeff_sub, Polynomial.coeff_mul_X,
      Polynomial.coeff_mul_C, ih, hQgt, zero_mul, sub_zero]

/-- Monic product `∏_{a ∈ s} (X - C a)` has `(s.card - 1)`-th coefficient `- s.sum` for `1 ≤ s.card`. -/
private lemma coeff_prod_X_sub_C_sub_one (s : Multiset ℂ) (hs : 1 ≤ s.card) :
    ((s.map (fun a => X - C a)).prod).coeff (s.card - 1) = -s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp at hs
  | cons a t ih =>
    set Q : ℂ[X] := (t.map (fun b => X - C b)).prod
    have hmul : ((a ::ₘ t).map (fun b => X - C b)).prod = Q * X - Q * C a := by
      simp only [Multiset.map_cons, Multiset.prod_cons, Q]; ring
    rw [hmul, Multiset.card_cons, Nat.add_sub_cancel, Polynomial.coeff_sub,
      Polynomial.coeff_mul_C, coeff_prod_X_sub_C_card t, one_mul, Multiset.sum_cons]
    cases ht : t.card with
    | zero =>
      have ht0 : t = 0 := Multiset.card_eq_zero.mp ht
      subst ht0
      simp [Polynomial.coeff_mul_X_zero]
    | succ k =>
      have h1 : 1 ≤ t.card := by omega
      have hih := ih h1
      rw [ht, Nat.add_sub_cancel] at hih
      rw [Polynomial.coeff_mul_X, hih]
      ring

/-- Triangle inequality on `Multiset ℂ` sums when every element has `‖a‖ ≤ 1`. -/
private lemma multiset_norm_sum_le_card (s : Multiset ℂ) (hs : ∀ a ∈ s, ‖a‖ ≤ 1) :
    ‖s.sum‖ ≤ (s.card : ℝ) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    have ha : ‖a‖ ≤ 1 := hs a (Multiset.mem_cons_self a t)
    have ht : ‖t.sum‖ ≤ (t.card : ℝ) := ih (fun b hb => hs b (Multiset.mem_cons_of_mem hb))
    linarith [norm_add_le a t.sum]

/-- Quadratic expansion bound for `∑_{a ∈ s} ‖a - ζ‖²` when `∀ a ∈ s, ‖a‖ ≤ 1` and `‖ζ‖² = 1`. -/
private lemma multiset_sum_normSq_sub_le (s : Multiset ℂ) (ζ : ℂ)
    (hs : ∀ a ∈ s, ‖a‖ ≤ 1) (hζ : Complex.normSq ζ = 1) :
    (s.map (fun a => Complex.normSq (a - ζ))).sum ≤
      2 * (s.card : ℝ) - 2 * (s.sum * starRingEnd ℂ ζ).re := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Multiset.sum_cons,
      Nat.cast_add, Nat.cast_one, add_mul, Complex.add_re]
    have ha : Complex.normSq a ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [hs a (Multiset.mem_cons_self a t), norm_nonneg a]
    have hstep : Complex.normSq (a - ζ) =
        Complex.normSq a + Complex.normSq ζ - 2 * (a * starRingEnd ℂ ζ).re := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.conj_re, Complex.conj_im]
      ring
    have ht := ih (fun b hb => hs b (Multiset.mem_cons_of_mem hb))
    linarith

/-- Nonnegativity of a `Multiset ℝ` sum whose elements are all `≥ 0`, with strict positivity if one is `> 0`. -/
private lemma multiset_sum_pos_of_nonneg_of_pos {s : Multiset ℝ}
    (hnn : ∀ x ∈ s, 0 ≤ x) {x₀ : ℝ} (hx₀ : x₀ ∈ s) (hpos : 0 < x₀) :
    0 < s.sum := by
  rcases Multiset.exists_cons_of_mem hx₀ with ⟨t, rfl⟩
  rw [Multiset.sum_cons]
  have ht : 0 ≤ t.sum := Multiset.sum_nonneg (fun y hy => hnn y (Multiset.mem_cons_of_mem hy))
  linarith

/-- **EXTERIOR & UNIT-CIRCLE LAGUERRE POLAR DERIVATIVE THEOREM ON `‖z‖ ≤ 1`**:
    If `P : ℂ[X]` is nonzero of degree `m ≥ 1` with all roots in `‖z‖ ≤ 1`, and `1 ≤ ‖ζ‖`,
    then EITHER `polarDeriv m ζ P = 0` (which occurs only when `‖ζ‖ = 1` and `P = c (X - ζ)^m`),
    OR `polarDeriv m ζ P` is nonzero of exact degree `m - 1` with all roots in `‖z‖ ≤ 1`. -/
theorem polarDeriv_unitDisk {m : ℕ} (hm : 1 ≤ m) {ζ : ℂ} (hζ : 1 ≤ ‖ζ‖) {P : ℂ[X]}
    (hP : P ≠ 0) (hdeg : P.natDegree = m) (hroots : ∀ a ∈ P.roots, ‖a‖ ≤ 1) :
    polarDeriv m ζ P = 0 ∨
      (polarDeriv m ζ P ≠ 0 ∧ (polarDeriv m ζ P).natDegree = m - 1 ∧
        ∀ w ∈ (polarDeriv m ζ P).roots, ‖w‖ ≤ 1) := by
  have hsplit : P.Splits := IsAlgClosed.splits P
  have hcard : P.roots.card = m := by rw [← hdeg]; exact hsplit.natDegree_eq_card_roots.symm
  set c : ℂ := P.leadingCoeff
  have hc_ne : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have hfac : C c * (P.roots.map fun a => X - C a).prod = P :=
    Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (by rw [hcard, hdeg])
  by_cases hall : ∀ a ∈ P.roots, a = ζ
  · left
    have hrep : P.roots = Multiset.replicate m ζ := Multiset.eq_replicate.mpr ⟨hcard, hall⟩
    have hPeq : P = C c * (X - C ζ) ^ m := by
      rw [← hfac, hrep, Multiset.map_replicate, Multiset.prod_replicate]
    rw [hPeq]
    unfold polarDeriv
    have hpow : (X - C ζ) ^ m = (X - C ζ) * (X - C ζ) ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    have hder : derivative (C c * (X - C ζ) ^ m) = C c * (C (m : ℂ) * (X - C ζ) ^ (m - 1)) := by
      rw [derivative_C_mul, derivative_pow, derivative_sub, derivative_X, derivative_C,
        sub_zero, mul_one, C_eq_natCast]
    rw [hder, hpow]
    ring
  · right
    push Not at hall
    rcases hall with ⟨a₀, ha₀_mem, ha₀_ne⟩
    -- 1. Show `(m : ℂ) * ζ ≠ P.roots.sum`
    have hsum_ne : (m : ℂ) * ζ - P.roots.sum ≠ 0 := by
      intro heq
      have hmsum : (m : ℂ) * ζ = P.roots.sum := sub_eq_zero.mp heq
      have hnorm_le : (m : ℝ) * ‖ζ‖ ≤ (m : ℝ) := by
        calc (m : ℝ) * ‖ζ‖
            = ‖(m : ℂ) * ζ‖ := by rw [norm_mul, Complex.norm_natCast]
          _ = ‖P.roots.sum‖ := by rw [hmsum]
          _ ≤ (P.roots.card : ℝ) := multiset_norm_sum_le_card P.roots hroots
          _ = (m : ℝ) := by rw [hcard]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hζ_le : ‖ζ‖ ≤ 1 := le_of_mul_le_mul_left (by linarith) hm_pos
      have hζ_eq : ‖ζ‖ = 1 := le_antisymm hζ_le hζ
      have hζ_ns : Complex.normSq ζ = 1 := by rw [Complex.normSq_eq_norm_sq, hζ_eq]; norm_num
      have hle0 : (P.roots.map (fun a => Complex.normSq (a - ζ))).sum ≤ 0 := by
        have h1 := multiset_sum_normSq_sub_le P.roots ζ hroots hζ_ns
        rw [hcard, ← hmsum] at h1
        have hre : ((m : ℂ) * ζ * starRingEnd ℂ ζ).re = (m : ℝ) := by
          rw [mul_assoc, Complex.mul_conj, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
            Complex.ofReal_re, hζ_ns, mul_one]
        linarith
      have hpos : 0 < (P.roots.map (fun a => Complex.normSq (a - ζ))).sum := by
        refine multiset_sum_pos_of_nonneg_of_pos ?_ ?_ (Complex.normSq_pos.mpr (sub_ne_zero.mpr ha₀_ne))
        · intro x hx
          rcases Multiset.mem_map.mp hx with ⟨a, _, rfl⟩
          exact Complex.normSq_nonneg _
        · exact Multiset.mem_map.mpr ⟨a₀, ha₀_mem, rfl⟩
      linarith
    -- 2. Leading coefficient at degree `m - 1` is `c * (m * ζ - P.roots.sum) ≠ 0`
    have hcoeff_m : P.coeff m = c := by
      rw [← hfac, Polynomial.coeff_C_mul, ← hcard, coeff_prod_X_sub_C_card, mul_one]
    have hcoeff_m1 : P.coeff (m - 1) = -(c * P.roots.sum) := by
      conv_lhs => rw [← hfac]
      rw [Polynomial.coeff_C_mul, ← hcard, coeff_prod_X_sub_C_sub_one P.roots (by omega)]
      ring
    have htop_ne : (polarDeriv m ζ P).coeff (m - 1) ≠ 0 := by
      rw [polarDeriv_coeff]
      have hm1_add : m - 1 + 1 = m := by omega
      rw [hm1_add, hcoeff_m, hcoeff_m1]
      have hcast_m1 : ((m - 1 : ℕ) : ℂ) = (m : ℂ) - 1 := by
        rw [Nat.cast_sub hm, Nat.cast_one]
      rw [hcast_m1]
      have hval : ((m : ℂ) - ((m : ℂ) - 1)) * -(c * P.roots.sum) +
          ζ * ((((m : ℂ) - 1) + 1) * c) = c * ((m : ℂ) * ζ - P.roots.sum) := by ring
      rw [hval]
      exact mul_ne_zero hc_ne hsum_ne
    have hQ_ne : polarDeriv m ζ P ≠ 0 := by
      intro h0; rw [h0, Polynomial.coeff_zero] at htop_ne; exact htop_ne rfl
    have hQ_deg_le : (polarDeriv m ζ P).natDegree ≤ m - 1 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [polarDeriv_coeff]
      by_cases hkm : k = m
      · rw [hkm]
        have hgt : P.coeff (m + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [sub_self, zero_mul, hgt, mul_zero, mul_zero, add_zero]
      · have hk1 : P.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hk2 : P.coeff (k + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hk1, hk2, mul_zero, mul_zero, mul_zero, add_zero]
    have hQ_deg : (polarDeriv m ζ P).natDegree = m - 1 :=
      le_antisymm hQ_deg_le (Polynomial.le_natDegree_of_ne_zero htop_ne)
    refine ⟨hQ_ne, hQ_deg, ?_⟩
    -- 3. All roots of `polarDeriv m ζ P` satisfy `‖w‖ ≤ 1`
    intro w hw
    by_contra hgt
    push Not at hgt
    have heval0 : (polarDeriv m ζ P).eval w = 0 := (Polynomial.mem_roots hQ_ne).mp hw
    have hw_ne : ∀ a ∈ P.roots, w - a ≠ 0 := by
      intro a ha heq
      have hwa : w = a := sub_eq_zero.mp heq
      rw [hwa] at hgt
      linarith [hroots a ha]
    rw [← hfac, eval_polarDeriv_factored m ζ w c P.roots hw_ne, hcard, sub_self, zero_add] at heval0
    have hprod_ne : (P.roots.map (fun a => w - a)).prod ≠ 0 := by
      intro h0
      rcases Multiset.prod_eq_zero_iff.mp h0 with hmem
      rcases Multiset.mem_map.mp hmem with ⟨a, ha, hwa0⟩
      exact hw_ne a ha hwa0
    have hsum0 : (P.roots.map (fun a => (a - ζ) / (a - w))).sum = 0 :=
      (mul_eq_zero.mp heval0).resolve_left (mul_ne_zero hc_ne hprod_ne)
    set α : ℂ := w * starRingEnd ℂ ζ - 1
    have hre0 : (P.roots.map (fun a => (α * ((a - ζ) / (a - w))).re)).sum = 0 := by
      have hmul0 : (α * (P.roots.map (fun a => (a - ζ) / (a - w))).sum).re = 0 := by
        rw [hsum0, mul_zero, Complex.zero_re]
      have hdist : ∀ s : Multiset ℂ,
          (α * s.sum).re = (s.map (fun x => (α * x).re)).sum := by
        intro s
        induction s using Multiset.induction_on with
        | empty => simp
        | cons x t ih =>
          rw [Multiset.sum_cons, mul_add, Complex.add_re, Multiset.map_cons, Multiset.sum_cons, ih]
      rw [hdist, Multiset.map_map] at hmul0
      exact hmul0
    have hre_pos : 0 < (P.roots.map (fun a => (α * ((a - ζ) / (a - w))).re)).sum := by
      refine multiset_sum_pos_of_nonneg_of_pos ?_ ?_
        (polarDeriv_re_pos_of_norm_gt (hroots a₀ ha₀_mem) hζ hgt ha₀_ne)
      · intro y hy
        rcases Multiset.mem_map.mp hy with ⟨a, ha, rfl⟩
        by_cases haζ : a = ζ
        · subst haζ; simp
        · exact le_of_lt (polarDeriv_re_pos_of_norm_gt (hroots a ha) hζ hgt haζ)
      · exact Multiset.mem_map.mpr ⟨a₀, ha₀_mem, rfl⟩
    linarith

/-- Iterated `d`-fold polar derivative of formal degree `m` with respect to pole `ζ`. -/
noncomputable def polarDerivIter : ℕ → ℕ → ℂ → ℂ[X] → ℂ[X]
  | _, 0, _, P => P
  | m, d + 1, ζ, P => polarDeriv (m - d) ζ (polarDerivIter m d ζ P)

/-- Descending coefficient step of `polarDeriv deg ζ`, matching `make_polar_step_raw` in Rust! -/
noncomputable def polarDerivStepCoeff (deg : ℕ) (ζ : ℂ) (b : Fin (deg + 1) → ℂ) : Fin deg → ℂ :=
  fun r => ζ * (((deg - r.val : ℕ) : ℂ) * b ⟨r.val, by omega⟩) +
    (((r.val + 1 : ℕ) : ℂ) * b ⟨r.val + 1, by omega⟩)

/-- Iterated descending coefficient vector of `polarDerivIter m d ζ`, matching `make_iter_polar_ops`! -/
noncomputable def polarDerivIterCoeff (m : ℕ) :
    (d : ℕ) → d ≤ m → ℂ → (Fin (m + 1) → ℂ) → Fin (m - d + 1) → ℂ
  | 0, _, _, a => fun r => a ⟨r.val, by omega⟩
  | d + 1, hd, ζ, a =>
      let prev := polarDerivIterCoeff m d (by omega) ζ a
      fun r =>
        polarDerivStepCoeff (m - d) ζ (fun j => prev ⟨j.val, by omega⟩) ⟨r.val, by omega⟩

/-- Exact descending-coefficient correspondence between `polarDerivIter` and `polarDerivIterCoeff`. -/
lemma polarDerivIterCoeff_eq_coeff (m : ℕ) (ζ : ℂ) (P : ℂ[X]) (a : Fin (m + 1) → ℂ)
    (ha : ∀ r : Fin (m + 1), a r = P.coeff (m - r.val)) :
    ∀ (d : ℕ) (hd : d ≤ m) (r : Fin (m - d + 1)),
      polarDerivIterCoeff m d hd ζ a r = (polarDerivIter m d ζ P).coeff (m - d - r.val) := by
  intro d
  induction d with
  | zero =>
    intro _ r
    simp only [polarDerivIterCoeff, polarDerivIter, Nat.sub_zero]
    exact ha ⟨r.val, by omega⟩
  | succ d ih =>
    intro hd r
    simp only [polarDerivIterCoeff, polarDerivIter, polarDerivStepCoeff]
    rw [polarDeriv_coeff]
    have h1 := ih (by omega) ⟨r.val, by omega⟩
    have h2 := ih (by omega) ⟨r.val + 1, by omega⟩
    have idx1 : m - d - r.val = m - (d + 1) - r.val + 1 := by omega
    have idx2 : m - d - (r.val + 1) = m - (d + 1) - r.val := by omega
    have hcoeff1 : (polarDerivIter m d ζ P).coeff (m - d - r.val) =
        (polarDerivIter m d ζ P).coeff (m - (d + 1) - r.val + 1) := congrArg _ idx1
    rw [h1, h2, hcoeff1, idx2]
    have hcast1 : ((m - d : ℕ) : ℂ) - ((m - (d + 1) - r.val : ℕ) : ℂ) = ((r.val + 1 : ℕ) : ℂ) := by
      have hnat : m - d = (m - (d + 1) - r.val) + (r.val + 1) := by omega
      have hc : ((m - d : ℕ) : ℂ) = ((m - (d + 1) - r.val : ℕ) : ℂ) + ((r.val + 1 : ℕ) : ℂ) := by
        exact_mod_cast hnat
      linear_combination hc
    have hcast2 : (((m - (d + 1) - r.val : ℕ) : ℂ) + 1) = ((m - d - r.val : ℕ) : ℂ) := by
      have hnat : (m - (d + 1) - r.val) + 1 = m - d - r.val := by omega
      exact_mod_cast hnat
    rw [hcast1, hcast2]
    ring

/-- Iterated `polarDerivIter m d ζ P` preserves all roots in `‖z‖ ≤ 1` (or vanishes identically). -/
lemma polarDerivIter_unitDisk {m : ℕ} {ζ : ℂ} (hζ : 1 ≤ ‖ζ‖) {P : ℂ[X]}
    (hP : P ≠ 0) (hdeg : P.natDegree = m) (hroots : ∀ a ∈ P.roots, ‖a‖ ≤ 1) :
    ∀ d < m,
      polarDerivIter m d ζ P = 0 ∨
        (polarDerivIter m d ζ P ≠ 0 ∧ (polarDerivIter m d ζ P).natDegree = m - d ∧
          ∀ w ∈ (polarDerivIter m d ζ P).roots, ‖w‖ ≤ 1) := by
  intro d
  induction d with
  | zero =>
    intro _
    right
    dsimp only [polarDerivIter]
    rw [Nat.sub_zero]
    exact ⟨hP, hdeg, hroots⟩
  | succ d ih =>
    intro hd
    simp only [polarDerivIter]
    rcases ih (by omega) with h0 | ⟨hne, hQdeg, hQroots⟩
    · left; rw [h0]; simp [polarDeriv]
    · exact polarDeriv_unitDisk (by omega) hζ hne hQdeg hQroots

/-- **EXTERIOR & UNIT-CIRCLE LAGUERRE POLAR DERIVATIVE SCHUR-COHN-FUJIWARA PSD HIERARCHY**:
    For EVERY `m ≥ 1`, `d < m`, `R > 0`, EVERY exterior or unit-circle pole `ζ : ℂ` (`1 ≤ ‖ζ‖`),
    EVERY `z : Fin m → ℂ` with `∀ t, ‖z t‖ ≤ R`, and EVERY vector `v : Fin (m - d) → ℂ`:
      `0 ≤ schurFujiwaraForm (polarDerivIterCoeff m d (le_of_lt hd) ζ (monicRootCoeffs m R z)) v`. -/
theorem schurFujiwara_polarDeriv_nonneg {m d : ℕ} (hd : d < m) {R : ℝ} (hR : 0 < R)
    {ζ : ℂ} (hζ : 1 ≤ ‖ζ‖) (z : Fin m → ℂ) (hz : ∀ t : Fin m, ‖z t‖ ≤ R)
    (v : Fin (m - d) → ℂ) :
    0 ≤ schurFujiwaraForm (polarDerivIterCoeff m d (le_of_lt hd) ζ (monicRootCoeffs m R z)) v := by
  set rvec : Fin m → ℂ := fun t => z t / (R : ℂ)
  set P : ℂ[X] := ∏ t : Fin m, (X - C (rvec t))
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun t _ => Polynomial.monic_X_sub_C (rvec t))
  have hP_ne : P ≠ 0 := hP_monic.ne_zero
  have hP_deg : P.natDegree = m := by
    dsimp only [P]
    rw [Polynomial.natDegree_prod_of_monic (Finset.univ : Finset (Fin m))
      (fun t => X - C (rvec t)) (fun t _ => Polynomial.monic_X_sub_C (rvec t))]
    simp
  have hP_roots : ∀ a ∈ P.roots, ‖a‖ ≤ 1 := by
    intro a ha
    have heval : P.eval a = 0 := (Polynomial.mem_roots hP_ne).mp ha
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at heval
    rcases heval with ⟨t, _, ht⟩
    simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at ht
    rw [ht]; dsimp only [rvec]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR)]
    exact (div_le_one hR).mpr (hz t)
  have ha_match : ∀ r : Fin (m + 1), monicRootCoeffs m R z r = P.coeff (m - r.val) := by
    intro r
    dsimp only [monicRootCoeffs, P]
    rw [prod_X_sub_C_coeff_eq_elemSym m rvec r.val (by omega)]
    have hrvec : elemSym m rvec r.val = elemSym m z r.val / (R : ℂ) ^ r.val := by
      have hfun : rvec = fun t => z t * (R : ℂ)⁻¹ := by ext t; dsimp only [rvec]; rw [div_eq_mul_inv]
      rw [hfun, elemSym_mul_scale, inv_pow, div_eq_mul_inv]
    rw [hrvec]; ring
  have hb_match := polarDerivIterCoeff_eq_coeff m ζ P (monicRootCoeffs m R z) ha_match d (le_of_lt hd)
  rcases polarDerivIter_unitDisk hζ hP_ne hP_deg hP_roots d hd with h0 | ⟨hQne, hQdeg, hQroots⟩
  · have hb0 : ∀ r : Fin (m - d + 1),
        polarDerivIterCoeff m d (le_of_lt hd) ζ (monicRootCoeffs m R z) r = 0 := by
      intro r; rw [hb_match r, h0, Polynomial.coeff_zero]
    unfold schurFujiwaraForm
    simp [hb0]
  · exact schurFujiwaraForm_nonneg_of_roots_le_one hQne hQdeg hQroots _ hb_match v

/-- **MASTER BOX-WIDE EXTERIOR POLAR + GAUSS-LUCAS SCHUR-COHN-FUJIWARA SOS CLOSURE THEOREM**:
    Closes an entire parameter box of `u : Fin k → ℂ` using ONE center SDP/Cholesky certificate
    combining BOTH ordinary Gauss-Lucas derivative cones (`d = 0..m-1`) AND arbitrarily many
    exterior/unit-circle Laguerre polar derivative cones (`1 ≤ ‖poles p‖`, `d = 0..m-1`),
    matching `PolarSchurSosTemplate` in Rust 1-to-1! -/
theorem kvar_polar_schur_sos_box_exceeds_one {n k m P_cnt L : ℕ} (hn : 2 ≤ n) (hkm : k + m = n - 1)
    {R c : ℝ} (hR : 0 < R) (hc : 1 < c)
    (u : Fin k → ℂ) (z : Fin m → ℂ) (hz : ∀ t : Fin m, ‖z t‖ ≤ R)
    (lam : Fin k → ℝ) (hlam_nn : ∀ i : Fin k, 0 ≤ lam i) (hlam_sum : ∑ i : Fin k, lam i = 1)
    (M_box : (Fin (m + 1) → ℂ) → ℝ)
    (hbox_le : ∀ a : Fin (m + 1) → ℂ,
      M_box a ≤ ∑ i : Fin k, lam i * ‖∑ r : Fin (m + 1), kvarAffineRow n k m R u i r * a r‖ ^ 2)
    (S : Fin m → ℕ)
    (w : (d : Fin m) → Fin (S d) → ℝ) (hw_nn : ∀ (d : Fin m) (s : Fin (S d)), 0 ≤ w d s)
    (v : (d : Fin m) → Fin (S d) → Fin (m - d.val) → ℂ)
    (poles : Fin P_cnt → ℂ) (hpoles : ∀ p : Fin P_cnt, 1 ≤ ‖poles p‖)
    (Sp : Fin P_cnt → Fin m → ℕ)
    (wp : (p : Fin P_cnt) → (d : Fin m) → Fin (Sp p d) → ℝ)
    (hwp_nn : ∀ (p : Fin P_cnt) (d : Fin m) (s : Fin (Sp p d)), 0 ≤ wp p d s)
    (vp : (p : Fin P_cnt) → (d : Fin m) → Fin (Sp p d) → Fin (m - d.val) → ℂ)
    (F : Fin L → (Fin (m + 1) → ℂ) → ℂ)
    (hsos_box : ∀ a : Fin (m + 1) → ℂ,
      M_box a - c * ‖a 0‖ ^ 2
        - (∑ d : Fin m, ∑ s : Fin (S d), w d s * schurFujiwaraForm (derivCoeff m d.val a) (v d s))
        - (∑ p : Fin P_cnt, ∑ d : Fin m, ∑ s : Fin (Sp p d),
            wp p d s * schurFujiwaraForm (polarDerivIterCoeff m d.val (le_of_lt d.isLt) (poles p) a) (vp p d s))
      = ∑ q : Fin L, ‖F q a‖ ^ 2) :
    ∃ j : Fin (n - 1), 1 < ‖(n : ℂ) * dualSmaleQuotient n (appendInvCrits hkm u z) j‖ := by
  set a : Fin (m + 1) → ℂ := monicRootCoeffs m R z
  have ha0 : ‖a 0‖ ^ 2 = 1 := by
    dsimp only [a, monicRootCoeffs]; simp [elemSym_zero_right]
  have hderiv_nn :
      0 ≤ ∑ d : Fin m, ∑ s : Fin (S d),
        w d s * schurFujiwaraForm (derivCoeff m d.val a) (v d s) := by
    apply Finset.sum_nonneg; intro d _
    apply Finset.sum_nonneg; intro s _
    exact mul_nonneg (hw_nn d s) (schurFujiwara_deriv_nonneg d.isLt hR z hz (v d s))
  have hpolar_nn :
      0 ≤ ∑ p : Fin P_cnt, ∑ d : Fin m, ∑ s : Fin (Sp p d),
        wp p d s * schurFujiwaraForm (polarDerivIterCoeff m d.val (le_of_lt d.isLt) (poles p) a) (vp p d s) := by
    apply Finset.sum_nonneg; intro p _
    apply Finset.sum_nonneg; intro d _
    apply Finset.sum_nonneg; intro s _
    exact mul_nonneg (hwp_nn p d s)
      (schurFujiwara_polarDeriv_nonneg d.isLt hR (hpoles p) z hz (vp p d s))
  have hF_nn : 0 ≤ ∑ q : Fin L, ‖F q a‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hM_ge : c ≤ M_box a := by
    have h := hsos_box a
    rw [ha0, mul_one] at h
    linarith
  have havg_gt : 1 < ∑ i : Fin k, lam i *
      ‖(n : ℂ) * dualSmaleQuotient n (appendInvCrits hkm u z) ((Fin.castAdd m i).cast hkm)‖ ^ 2 := by
    simp_rw [dualSmaleQuotient_append_eq_affine_dot hn hkm hR u z]
    linarith [hbox_le a]
  by_contra hall_le
  push Not at hall_le
  have havg_le :
      (∑ i : Fin k, lam i *
        ‖(n : ℂ) * dualSmaleQuotient n (appendInvCrits hkm u z) ((Fin.castAdd m i).cast hkm)‖ ^ 2) ≤ 1 := by
    calc (∑ i : Fin k, lam i *
            ‖(n : ℂ) * dualSmaleQuotient n (appendInvCrits hkm u z) ((Fin.castAdd m i).cast hkm)‖ ^ 2)
        ≤ ∑ i : Fin k, lam i * 1 := by
          apply Finset.sum_le_sum; intro i _
          have hi := hall_le ((Fin.castAdd m i).cast hkm)
          have hsq : ‖(n : ℂ) * dualSmaleQuotient n (appendInvCrits hkm u z) ((Fin.castAdd m i).cast hkm)‖ ^ 2 ≤ 1 := by
            nlinarith [norm_nonneg ((n : ℂ) * dualSmaleQuotient n (appendInvCrits hkm u z) ((Fin.castAdd m i).cast hkm))]
          exact mul_le_mul_of_nonneg_left hsq (hlam_nn i)
      _ = ∑ i : Fin k, lam i := by simp
      _ = 1 := hlam_sum
  linarith

end DualSmale11
