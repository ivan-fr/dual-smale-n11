/-
  DualSmale11/Defs.lean

  Core definitions and the all-degree (`n ≥ 2`) Fundamental Theorem of Algebra bridge
  for the L^p Dual Smale Mean Value Functional:
    Φ_{n,p}(P) := (1 / (n - 1)) * ∑_{ζ ∈ roots(P')} ‖n * P(ζ) / ζ‖^p
  connecting arbitrary normalized polynomials `P : ℂ[X]` (`P.natDegree = n`, `P(0) = 0`, `P'(0) = 1`)
  directly to their inverse-critical-point parameterization `w : Fin (n - 1) → ℂ`.
-/

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

open scoped BigOperators
open Polynomial Complex

namespace DualSmale11

/-- Elementary symmetric polynomial `e_k(z_0, ..., z_{m-1})` of degree `k` in `m` variables. -/
noncomputable def elemSym : (m : ℕ) → (Fin m → ℂ) → ℕ → ℂ
  | 0, _, 0 => 1
  | 0, _, _ + 1 => 0
  | _ + 1, _, 0 => 1
  | m + 1, z, k + 1 =>
      elemSym m (fun i => z i.castSucc) (k + 1) +
      z (Fin.last m) * elemSym m (fun i => z i.castSucc) k

lemma elemSym_const (m : ℕ) (ζ : ℂ) :
    ∀ k, elemSym m (fun _ => ζ) k = (Nat.choose m k : ℂ) * ζ ^ k := by
  induction m with
  | zero =>
    intro k; cases k <;> simp [elemSym]
  | succ m ih =>
    intro k
    cases k with
    | zero => simp [elemSym]
    | succ k =>
      simp only [elemSym, ih, Nat.choose_succ_succ, Nat.cast_add]
      ring

lemma elemSym_eq_zero_of_lt :
    ∀ (n : ℕ) (v : Fin n → ℂ) (k : ℕ), n < k → elemSym n v k = 0 := by
  intro n
  induction n with
  | zero => intro v k hk; cases k with | zero => omega | succ k => simp [elemSym]
  | succ n ihn =>
    intro v k hk
    cases k with
    | zero => omega
    | succ k =>
      simp only [elemSym]
      rw [ihn _ (k + 1) (by omega), ihn _ k (by omega), mul_zero, add_zero]

lemma elemSym_mul_scale (m : ℕ) (u : Fin m → ℂ) (c : ℂ) (d : ℕ) :
    elemSym m (fun i => u i * c) d = elemSym m u d * c ^ d := by
  induction m generalizing d with
  | zero => cases d <;> simp [elemSym]
  | succ m ih =>
    cases d with
    | zero => simp [elemSym]
    | succ d => simp only [elemSym, ih]; ring

lemma elemSym_zero_right (m : ℕ) (w : Fin m → ℂ) : elemSym m w 0 = 1 := by
  cases m <;> rfl

lemma elemSym_one_right (m : ℕ) (w : Fin m → ℂ) :
    elemSym m w 1 = ∑ i : Fin m, w i := by
  induction m with
  | zero => simp [elemSym]
  | succ m ih =>
    simp only [elemSym, elemSym_zero_right, mul_one, ih, Fin.sum_univ_castSucc]

private lemma eval_finset_sum_c {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (z : ℂ) :
    (∑ i ∈ s, f i).eval z = ∑ i ∈ s, (f i).eval z := by
  change (Polynomial.evalRingHom z) (∑ i ∈ s, f i) = ∑ i ∈ s, (Polynomial.evalRingHom z) (f i)
  exact map_sum (Polynomial.evalRingHom z) f s

theorem prod_one_sub_eq_sum_elemSym :
    ∀ (m : ℕ) (w : Fin m → ℂ) (z : ℂ),
      (∏ k : Fin m, (1 - w k * z)) = ∑ d ∈ Finset.range (m + 1), (-1 : ℂ) ^ d * elemSym m w d * z ^ d := by
  intro m
  induction m with
  | zero => intro w z; simp [elemSym]
  | succ m ih =>
    intro w z
    rw [Fin.prod_univ_castSucc, ih (fun i => w i.castSucc) z]
    have hlast : elemSym m (fun i => w i.castSucc) (m + 1) = 0 :=
      elemSym_eq_zero_of_lt m _ (m + 1) (by omega)
    symm
    rw [Finset.sum_range_succ']
    have he0_succ : elemSym (m + 1) w 0 = 1 := rfl
    rw [he0_succ]; simp only [pow_zero, mul_one]
    have hsplit : ∑ d ∈ Finset.range (m + 1),
        (-1 : ℂ) ^ (d + 1) * elemSym (m + 1) w (d + 1) * z ^ (d + 1) =
        (∑ d ∈ Finset.range (m + 1), (-1 : ℂ) ^ (d + 1) * elemSym m (fun i => w i.castSucc) (d + 1) * z ^ (d + 1)) -
        (w (Fin.last m) * z) * (∑ d ∈ Finset.range (m + 1), (-1 : ℂ) ^ d * elemSym m (fun i => w i.castSucc) d * z ^ d) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro d _; dsimp only [elemSym]; ring
    rw [hsplit]
    have h1 : (∑ d ∈ Finset.range (m + 1),
        (-1 : ℂ) ^ (d + 1) * elemSym m (fun i => w i.castSucc) (d + 1) * z ^ (d + 1)) + 1 =
        ∑ d ∈ Finset.range (m + 1), (-1 : ℂ) ^ d * elemSym m (fun i => w i.castSucc) d * z ^ d := by
      rw [Finset.sum_range_succ, hlast, mul_zero, zero_mul, add_zero]
      rw [Finset.sum_range_succ']
      have he0 : elemSym m (fun i => w i.castSucc) 0 = 1 := by cases m <;> rfl
      simp [he0]
    linear_combination h1

theorem elemSym_comp_equiv (m : ℕ) (w : Fin m → ℂ) (σ : Equiv.Perm (Fin m)) (d : ℕ) :
    elemSym m (fun i => w (σ i)) d = elemSym m w d := by
  by_cases hd : m < d
  · rw [elemSym_eq_zero_of_lt m _ d hd, elemSym_eq_zero_of_lt m _ d hd]
  · set P₁ : ℂ[X] := ∑ k ∈ Finset.range (m + 1), C ((-1 : ℂ) ^ k * elemSym m (fun i => w (σ i)) k) * X ^ k
    set P₂ : ℂ[X] := ∑ k ∈ Finset.range (m + 1), C ((-1 : ℂ) ^ k * elemSym m w k) * X ^ k
    have heval : ∀ z : ℂ, P₁.eval z = P₂.eval z := by
      intro z
      have h1 : P₁.eval z = ∏ k : Fin m, (1 - w (σ k) * z) := by
        dsimp [P₁]; rw [eval_finset_sum_c, prod_one_sub_eq_sum_elemSym]
        apply Finset.sum_congr rfl; intro k _; simp
      have h2 : P₂.eval z = ∏ k : Fin m, (1 - w k * z) := by
        dsimp [P₂]; rw [eval_finset_sum_c, prod_one_sub_eq_sum_elemSym]
        apply Finset.sum_congr rfl; intro k _; simp
      rw [h1, h2]
      exact Equiv.prod_comp σ (fun k => 1 - w k * z)
    have hPeq : P₁ = P₂ := Polynomial.funext heval
    have hcoeff := congrArg (fun P => P.coeff d) hPeq
    have hc1 : P₁.coeff d = (-1 : ℂ) ^ d * elemSym m (fun i => w (σ i)) d := by
      dsimp [P₁]
      change (Polynomial.lcoeff ℂ d) (∑ k ∈ Finset.range (m + 1), _) = _
      rw [map_sum, Finset.sum_eq_single d]
      · rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]; simp
      · intro b _ hbd; rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]; simp [Ne.symm hbd]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    have hc2 : P₂.coeff d = (-1 : ℂ) ^ d * elemSym m w d := by
      dsimp [P₂]
      change (Polynomial.lcoeff ℂ d) (∑ k ∈ Finset.range (m + 1), _) = _
      rw [map_sum, Finset.sum_eq_single d]
      · rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]; simp
      · intro b _ hbd; rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]; simp [Ne.symm hbd]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    rw [hc1, hc2] at hcoeff
    exact mul_left_cancel₀ (pow_ne_zero d (by norm_num : (-1 : ℂ) ≠ 0)) hcoeff

/-- Normalized critical-point divided difference `Q_j(w) = P(ζ_j) / ζ_j` for inverse critical points `w`. -/
noncomputable def dualSmaleQuotient (n : ℕ) (w : Fin (n - 1) → ℂ) (j : Fin (n - 1)) : ℂ :=
  ∑ m ∈ Finset.range n, ((-1 : ℂ) ^ m / ((m + 1 : ℕ) : ℂ)) * elemSym (n - 1) (fun k => w k / w j) m

/-- Polynomial `P_w(z) = ∑_{m=0}^{n-1} (-1)^m e_m(w) z^{m+1} / (m + 1)` with `P_w(0)=0, P_w'(0)=1`. -/
noncomputable def polyFromInvCrits (n : ℕ) (w : Fin (n - 1) → ℂ) : ℂ[X] :=
  ∑ m ∈ Finset.range n, C (((-1 : ℂ) ^ m / ((m + 1 : ℕ) : ℂ)) * elemSym (n - 1) w m) * X ^ (m + 1)

/-- The `L^p` Dual Smale mean value functional `Φ_{n,p}(w) = (1/(n-1)) ∑_j ‖n * Q_j(w)‖^p`. -/
noncomputable def phiLp (n : ℕ) (p : ℝ) (w : Fin (n - 1) → ℂ) : ℝ :=
  (1 / ((n - 1 : ℕ) : ℝ)) * ∑ j : Fin (n - 1), ‖(n : ℂ) * dualSmaleQuotient n w j‖ ^ p

/-- The `L^2` Dual Smale functional `Φ_{n,2}(w) = (1/(n-1)) ∑_j ‖n * Q_j(w)‖^2`. -/
noncomputable def phiL2 (n : ℕ) (w : Fin (n - 1) → ℂ) : ℝ :=
  (1 / ((n - 1 : ℕ) : ℝ)) * ∑ j : Fin (n - 1), ‖(n : ℂ) * dualSmaleQuotient n w j‖ ^ (2 : ℕ)

/-- The `L^4` Dual Smale functional `Φ_{n,4}(w) = (1/(n-1)) ∑_j ‖n * Q_j(w)‖^4`. -/
noncomputable def phiL4 (n : ℕ) (w : Fin (n - 1) → ℂ) : ℝ :=
  (1 / ((n - 1 : ℕ) : ℝ)) * ∑ j : Fin (n - 1), ‖(n : ℂ) * dualSmaleQuotient n w j‖ ^ (4 : ℕ)

/-- Intrinsic `L^p` Dual Smale functional directly on any polynomial `P : ℂ[X]` (counting critical
    points with algebraic multiplicity via `(derivative P).roots`). -/
noncomputable def polyPhiLp (n : ℕ) (p : ℝ) (P : ℂ[X]) : ℝ :=
  (1 / ((n - 1 : ℕ) : ℝ)) * ((derivative P).roots.map (fun ζ => ‖(n : ℂ) * (P.eval ζ / ζ)‖ ^ p)).sum

lemma phiLp_two_eq_phiL2 (n : ℕ) (w : Fin (n - 1) → ℂ) : phiLp n 2 w = phiL2 n w := by
  unfold phiLp phiL2
  apply congrArg ((1 / ((n - 1 : ℕ) : ℝ)) * ·)
  apply Finset.sum_congr rfl
  intro j _
  exact Real.rpow_two _

lemma phiLp_four_eq_phiL4 (n : ℕ) (w : Fin (n - 1) → ℂ) : phiLp n 4 w = phiL4 n w := by
  unfold phiLp phiL4
  apply congrArg ((1 / ((n - 1 : ℕ) : ℝ)) * ·)
  apply Finset.sum_congr rfl
  intro j _
  have : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
  rw [this, Real.rpow_natCast]

lemma dualSmaleQuotient_scale {n : ℕ} (w : Fin (n - 1) → ℂ) (j : Fin (n - 1))
    {c : ℂ} (hc : c ≠ 0) :
    dualSmaleQuotient n (fun k => c * w k) j = dualSmaleQuotient n w j := by
  unfold dualSmaleQuotient
  apply Finset.sum_congr rfl
  intro m _
  congr 1
  have hfun : (fun k => c * w k / (c * w j)) = (fun k => w k / w j) := by
    ext k; exact mul_div_mul_left (w k) (w j) hc
  rw [hfun]

lemma phiLp_scale {n : ℕ} (p : ℝ) (w : Fin (n - 1) → ℂ) {c : ℂ} (hc : c ≠ 0) :
    phiLp n p (fun k => c * w k) = phiLp n p w := by
  unfold phiLp
  apply congrArg ((1 / ((n - 1 : ℕ) : ℝ)) * ·)
  apply Finset.sum_congr rfl
  intro j _
  rw [dualSmaleQuotient_scale w j hc]

lemma phiL2_scale {n : ℕ} (w : Fin (n - 1) → ℂ) {c : ℂ} (hc : c ≠ 0) :
    phiL2 n (fun k => c * w k) = phiL2 n w := by
  rw [← phiLp_two_eq_phiL2, ← phiLp_two_eq_phiL2, phiLp_scale 2 w hc]

lemma phiL4_scale {n : ℕ} (w : Fin (n - 1) → ℂ) {c : ℂ} (hc : c ≠ 0) :
    phiL4 n (fun k => c * w k) = phiL4 n w := by
  rw [← phiLp_four_eq_phiL4, ← phiLp_four_eq_phiL4, phiLp_scale 4 w hc]

lemma dualSmaleQuotient_comp_equiv {n : ℕ} (w : Fin (n - 1) → ℂ) (σ : Equiv.Perm (Fin (n - 1)))
    (j : Fin (n - 1)) :
    dualSmaleQuotient n (fun k => w (σ k)) j = dualSmaleQuotient n w (σ j) := by
  unfold dualSmaleQuotient
  apply Finset.sum_congr rfl
  intro m _
  congr 1
  exact elemSym_comp_equiv (n - 1) (fun k => w k / w (σ j)) σ m

lemma phiLp_comp_equiv {n : ℕ} (p : ℝ) (w : Fin (n - 1) → ℂ) (σ : Equiv.Perm (Fin (n - 1))) :
    phiLp n p (fun k => w (σ k)) = phiLp n p w := by
  unfold phiLp
  apply congrArg ((1 / ((n - 1 : ℕ) : ℝ)) * ·)
  have h1 : ∑ j : Fin (n - 1), ‖(n : ℂ) * dualSmaleQuotient n (fun k => w (σ k)) j‖ ^ p =
      ∑ j : Fin (n - 1), ‖(n : ℂ) * dualSmaleQuotient n w (σ j)‖ ^ p := by
    apply Finset.sum_congr rfl; intro j _; rw [dualSmaleQuotient_comp_equiv]
  rw [h1]
  exact Equiv.sum_comp σ (fun j => ‖(n : ℂ) * dualSmaleQuotient n w j‖ ^ p)

lemma polyFromInvCrits_eval_zero (n : ℕ) (w : Fin (n - 1) → ℂ) :
    (polyFromInvCrits n w).eval 0 = 0 := by
  unfold polyFromInvCrits
  rw [eval_finset_sum_c]
  apply Finset.sum_eq_zero; intro m _; simp

theorem derivative_polyFromInvCrits (n : ℕ) (w : Fin (n - 1) → ℂ) :
    derivative (polyFromInvCrits n w) =
      ∑ m ∈ Finset.range n, C ((-1 : ℂ) ^ m * elemSym (n - 1) w m) * X ^ m := by
  unfold polyFromInvCrits
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow]
  have hm : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  rw [Nat.add_sub_cancel, ← mul_assoc, ← map_mul]
  congr 2
  field_simp [hm]

theorem eval_div_eq_dualSmaleQuotient {n : ℕ} (w : Fin (n - 1) → ℂ)
    (j : Fin (n - 1)) (hwj : w j ≠ 0) :
    (polyFromInvCrits n w).eval (w j)⁻¹ / (w j)⁻¹ = dualSmaleQuotient n w j := by
  unfold polyFromInvCrits dualSmaleQuotient
  rw [eval_finset_sum_c, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro m _
  simp only [eval_mul, eval_C, eval_pow, eval_X, div_eq_mul_inv]
  rw [elemSym_mul_scale]
  field_simp [hwj]
  rw [pow_succ']
  have h1 : w j * (1 / w j) = 1 := mul_one_div_cancel hwj
  linear_combination (elemSym (n - 1) w m * (1 / w j) ^ m) * h1

theorem eq_of_derivative_eq_of_eval_zero (A B : ℂ[X])
    (hderiv : derivative A = derivative B)
    (heval0 : A.eval 0 = B.eval 0) : A = B := by
  ext k
  cases k with
  | zero =>
    simpa [Polynomial.coeff_zero_eq_eval_zero] using heval0
  | succ m =>
    have hcoeff := congrArg (fun p : ℂ[X] => p.coeff m) hderiv
    simp only [Polynomial.coeff_derivative] at hcoeff
    have hm : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    exact mul_right_cancel₀ hm (by simpa [Nat.cast_add, Nat.cast_one] using hcoeff)

theorem natDegree_derivative_eq_sub_one {n : ℕ} (hn : 1 ≤ n) (P : ℂ[X])
    (hdeg : P.natDegree = n) : (derivative P).natDegree = n - 1 := by
  have hle : (derivative P).natDegree ≤ n - 1 := by
    calc (derivative P).natDegree ≤ P.natDegree - 1 := Polynomial.natDegree_derivative_le P
      _ = n - 1 := by rw [hdeg]
  have hne : (derivative P).coeff (n - 1) ≠ 0 := by
    rw [Polynomial.coeff_derivative]
    have hsub : (n - 1) + 1 = n := Nat.sub_add_cancel hn
    rw [hsub]
    have hlc : P.coeff n ≠ 0 := by
      rw [← hdeg]
      apply Polynomial.leadingCoeff_ne_zero.mpr
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hdeg
      omega
    have hn0 : ((n - 1 : ℕ) : ℂ) + 1 ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero (n - 1)
    exact mul_ne_zero hlc hn0
  have hge : n - 1 ≤ (derivative P).natDegree := Polynomial.le_natDegree_of_ne_zero hne
  omega

/-- **All-Degree (`n ≥ 2`) Fundamental Theorem of Algebra Bridge**:
    Every normalized polynomial `P : ℂ[X]` (`P.natDegree = n`, `P(0) = 0`, `P'(0) = 1`)
    admits an `(n - 1)`-tuple of nonzero inverse critical points `w : Fin (n - 1) → ℂ`
    with `P = polyFromInvCrits n w` and `(derivative P).roots = (List.ofFn (fun k => (w k)⁻¹) : Multiset ℂ)`. -/
theorem exists_invCrits_representation {n : ℕ} (hn : 2 ≤ n) (P : ℂ[X])
    (hdeg : P.natDegree = n)
    (hP0 : P.eval 0 = 0)
    (hP'0 : (derivative P).eval 0 = 1) :
    ∃ w : Fin (n - 1) → ℂ, (∀ j, w j ≠ 0) ∧
      P = polyFromInvCrits n w ∧
      (derivative P).roots = (List.ofFn (fun k => (w k)⁻¹) : Multiset ℂ) := by
  set Q : ℂ[X] := derivative P
  have hQdeg : Q.natDegree = n - 1 := natDegree_derivative_eq_sub_one (by omega) P hdeg
  have hQne : Q ≠ 0 := by
    intro h0; rw [h0, Polynomial.eval_zero] at hP'0; exact zero_ne_one hP'0
  have hsplits : Q.Splits := IsAlgClosed.splits Q
  have hcard : Q.roots.card = n - 1 := by
    rw [Polynomial.Splits.natDegree_eq_card_roots hsplits |>.symm, hQdeg]
  have hQ_fac : Q = C Q.leadingCoeff * (Q.roots.map (fun a => X - C a)).prod :=
    (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (by rw [hcard, hQdeg])).symm
  let L : List ℂ := Q.roots.toList
  have hL_len : L.length = n - 1 := by simp [L, hcard]
  have hL_coe : (L : Multiset ℂ) = Q.roots := Multiset.coe_toList Q.roots
  let ζ : Fin (n - 1) → ℂ := fun k => L.get (Fin.cast hL_len.symm k)
  have hζ_ne : ∀ k : Fin (n - 1), ζ k ≠ 0 := by
    intro k h0
    have hmemL : ζ k ∈ L := List.get_mem L (Fin.cast hL_len.symm k)
    have hmemR : ζ k ∈ Q.roots := by rw [← hL_coe]; exact Multiset.mem_coe.mpr hmemL
    have hroot : Q.eval (ζ k) = 0 := (Polynomial.mem_roots hQne).mp hmemR
    rw [h0] at hroot
    exact one_ne_zero (hP'0.symm.trans hroot)
  let w : Fin (n - 1) → ℂ := fun k => (ζ k)⁻¹
  have hw_ne : ∀ k : Fin (n - 1), w k ≠ 0 := fun k => inv_ne_zero (hζ_ne k)
  have hL_ofFn : List.ofFn (fun k => (w k)⁻¹) = L := by
    apply List.ext_getElem
    · simp [hL_len]
    · intro i hi1 hi2
      simp [w, ζ]
  have hroots_eq : Q.roots = (List.ofFn (fun k => (w k)⁻¹) : Multiset ℂ) := by
    rw [hL_ofFn, hL_coe]
  have hQ_eval_prod : ∀ z : ℂ, Q.eval z = Q.leadingCoeff * ∏ k : Fin (n - 1), (z - ζ k) := by
    intro z
    conv_lhs => rw [hQ_fac]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map]
    congr 1
    rw [← hL_coe]
    have h1 : (Multiset.map (Polynomial.eval z ∘ fun a : ℂ => X - C a) (L : Multiset ℂ)).prod =
        (L.map (fun a : ℂ => z - a)).prod := by
      rw [Multiset.map_coe, Multiset.prod_coe]
      congr 1
      apply List.map_congr_left; intro a _; simp
    rw [h1, ← List.prod_ofFn]
    have hlist : L.map (fun a : ℂ => z - a) = List.ofFn (fun k : Fin (n - 1) => z - ζ k) := by
      apply List.ext_getElem
      · simp [hL_len]
      · intro i hi1 hi2; simp [ζ]
    rw [hlist]
  have h0_prod : Q.leadingCoeff * ∏ k : Fin (n - 1), (-ζ k) = 1 := by
    have := hQ_eval_prod 0
    simpa [hP'0] using this.symm
  have hQ_eval_w : ∀ z : ℂ, Q.eval z = ∏ k : Fin (n - 1), (1 - w k * z) := by
    intro z
    have hlc : Q.leadingCoeff = (∏ k : Fin (n - 1), (-ζ k))⁻¹ :=
      eq_inv_of_mul_eq_one_left h0_prod
    rw [hQ_eval_prod z, hlc, inv_mul_eq_div, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro k _
    have hk : ζ k ≠ 0 := hζ_ne k
    dsimp only [w]; field_simp [hk]; ring
  have hderiv_eq : derivative P = derivative (polyFromInvCrits n w) := by
    apply Polynomial.funext
    intro z
    change Q.eval z = (derivative (polyFromInvCrits n w)).eval z
    rw [hQ_eval_w z, prod_one_sub_eq_sum_elemSym, derivative_polyFromInvCrits]
    have hnn : (n - 1) + 1 = n := Nat.sub_add_cancel (by omega)
    rw [hnn]
    have heval_sum : (∑ m ∈ Finset.range n, C ((-1 : ℂ) ^ m * elemSym (n - 1) w m) * X ^ m).eval z =
        ∑ m ∈ Finset.range n, (-1 : ℂ) ^ m * elemSym (n - 1) w m * z ^ m := by
      change (Polynomial.evalRingHom z) _ = _
      rw [map_sum]; apply Finset.sum_congr rfl; intro m _; simp
    exact heval_sum.symm
  refine ⟨w, hw_ne, eq_of_derivative_eq_of_eval_zero P (polyFromInvCrits n w) hderiv_eq ?_, hroots_eq⟩
  rw [hP0, polyFromInvCrits_eval_zero]

/-- Bridge connecting the intrinsic polynomial functional `polyPhiLp` to `phiLp` on `w`. -/
theorem polyPhiLp_eq_phiLp {n : ℕ} (p : ℝ) (P : ℂ[X]) (w : Fin (n - 1) → ℂ)
    (hw : ∀ j, w j ≠ 0)
    (hP : P = polyFromInvCrits n w)
    (hroots : (derivative P).roots = (List.ofFn (fun k => (w k)⁻¹) : Multiset ℂ)) :
    polyPhiLp n p P = phiLp n p w := by
  unfold polyPhiLp phiLp
  congr 1
  rw [hroots, Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [Function.comp_apply]
  rw [hP, eval_div_eq_dualSmaleQuotient w j (hw j)]

/-- Closed form of the unique extremal polynomial `P_c(z) = (1 - (1 - c*z)^n) / (n*c)`. -/
theorem polyFromInvCrits_const_eval {n : ℕ} (hn : 1 ≤ n) (c : ℂ) (hc : c ≠ 0) (z : ℂ) :
    (polyFromInvCrits n (fun _ => c)).eval z = (1 - (1 - c * z) ^ n) / ((n : ℂ) * c) := by
  let R : ℂ[X] := C (((n : ℂ) * c)⁻¹) * (1 - (1 - C c * X) ^ n)
  have hR0 : R.eval 0 = 0 := by simp [R]
  have hRderiv : derivative R = derivative (polyFromInvCrits n (fun _ => c)) := by
    apply Polynomial.funext
    intro t
    have h1 : (derivative R).eval t = (1 - c * t) ^ (n - 1) := by
      have hd : derivative R = C (((n : ℂ) * c)⁻¹) * (C (n : ℂ) * (1 - C c * X) ^ (n - 1) * C c) := by
        dsimp only [R]
        rw [derivative_mul, derivative_C, zero_mul, zero_add,
            derivative_sub, derivative_one, zero_sub, derivative_pow]
        have hd2 : derivative (1 - C c * X) = -C c := by
          rw [derivative_sub, derivative_one, derivative_mul, derivative_C, zero_mul, zero_add,
              derivative_X, mul_one, zero_sub]
        rw [hd2]; ring
      rw [hd]
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_one, eval_X]
      field_simp [hn0, hc]
    have h2 : (derivative (polyFromInvCrits n (fun _ => c))).eval t = (1 - c * t) ^ (n - 1) := by
      rw [derivative_polyFromInvCrits]
      have hev : (∑ m ∈ Finset.range n, C ((-1 : ℂ) ^ m * elemSym (n - 1) (fun _ => c) m) * X ^ m).eval t =
          ∑ m ∈ Finset.range ((n - 1) + 1), (-1 : ℂ) ^ m * elemSym (n - 1) (fun _ => c) m * t ^ m := by
        have hnn : (n - 1) + 1 = n := Nat.sub_add_cancel hn
        rw [hnn]
        change (Polynomial.evalRingHom t) _ = _
        rw [map_sum]; apply Finset.sum_congr rfl; intro m _; simp
      rw [hev, ← prod_one_sub_eq_sum_elemSym]
      simp
    rw [h1, h2]
  have hPeq : polyFromInvCrits n (fun _ => c) = R :=
    eq_of_derivative_eq_of_eval_zero _ _ hRderiv.symm (by rw [polyFromInvCrits_eval_zero, hR0])
  rw [hPeq]
  simp only [R, eval_mul, eval_C, eval_sub, eval_one, eval_pow, eval_X]
  rw [div_eq_inv_mul]

/-- Every `(w k)⁻¹` is a root of `derivative (polyFromInvCrits n w)`. -/
theorem is_critical_point_inv {n : ℕ} (hn : 1 ≤ n) (w : Fin (n - 1) → ℂ)
    (j : Fin (n - 1)) (hwj : w j ≠ 0) :
    (derivative (polyFromInvCrits n w)).eval (w j)⁻¹ = 0 := by
  rw [derivative_polyFromInvCrits, eval_finset_sum_c]
  have h1 : ∑ m ∈ Finset.range n,
      (C ((-1 : ℂ) ^ m * elemSym (n - 1) w m) * X ^ m).eval (w j)⁻¹ =
      ∑ m ∈ Finset.range ((n - 1) + 1), (-1 : ℂ) ^ m * elemSym (n - 1) w m * ((w j)⁻¹) ^ m := by
    have hnn : (n - 1) + 1 = n := Nat.sub_add_cancel hn
    rw [hnn]; apply Finset.sum_congr rfl; intro m _; simp
  rw [h1, ← prod_one_sub_eq_sum_elemSym]
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  rw [mul_inv_cancel₀ hwj, sub_self]

end DualSmale11
