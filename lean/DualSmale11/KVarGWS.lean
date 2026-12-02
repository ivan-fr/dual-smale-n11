/-
  DualSmale11/KVarGWS.lean

  Complete General-`k` Grace-Walsh-Szegő Reduction & Degree-11 Normalized Symmetry Architecture:

  1. Exact Conjugation Symmetry of `dualSmaleQuotient`.
  2. Exact `elemSym_append` Splitting Identity for `Fin.append u z`.
  3. Exact All-`(n, k)` Multiaffine Representation of `n * Q_i(u ‖ z)` as `symMultiaffine m`.
  4. Master All-`(n, k)` Complex-Combination GWS Closure Theorem (`kvar_gws_combo_exceeds_one`)
     covering 0-var (Stage 1b), 1-var (Stage 1d), 2-var, 3-var, 4-var, ..., `(n - 2)`-var GWS
     uniformly, plus direct Schur-Cohn + Circle SOS and Center-to-Box Homotopy corollaries.
  5. Three Complete Degree-11 Literal-Polynomial (`P : ℂ[X]`) Reduction Theorems integrating
     our zero-box Stage-0 local ball (`δ = 1 / 5`), max-modulus normalization, conjugation
     symmetry (`0 ≤ (w 1).im`), and modulus / distance-from-1 sorting:
       - `dual_smale_11_reduce_to_outside_stage0` (Ordering C: `1/5 < ‖w 1 - 1‖`, `w 2..w 9` sorted)
       - `dual_smale_11_reduce_to_modulus_sorted` (Ordering B: `w 1..w 9` sorted, `∃ j, 1/5 < ‖w j - 1‖`)
       - `dual_smale_11_reduce_to_max_dist1`      (Ordering A: `1/5 < ‖w 1 - 1‖` maximal over `Fin 10`)
-/

import DualSmale11.Defs
import DualSmale11.Stage0LocalBall
import DualSmale11.GraceWalshSzego
import DualSmale11.SchurCohn
import Mathlib.Data.Fin.Tuple.Sort

open scoped BigOperators
open Polynomial Complex

namespace DualSmale11

/-! ### Part 1: Exact Conjugation Symmetry & `elemSym` Append Identity -/

lemma elemSym_conj : ∀ (m : ℕ) (v : Fin m → ℂ) (k : ℕ),
    elemSym m (fun i => starRingEnd ℂ (v i)) k = starRingEnd ℂ (elemSym m v k) := by
  intro m
  induction m with
  | zero => intro v k; cases k <;> simp [elemSym]
  | succ m ih =>
    intro v k
    cases k with
    | zero => simp [elemSym]
    | succ k =>
      simp only [elemSym, map_add, map_mul]
      rw [ih (fun i => v i.castSucc) (k + 1), ih (fun i => v i.castSucc) k]

theorem dualSmaleQuotient_conj {n : ℕ} (w : Fin (n - 1) → ℂ) (j : Fin (n - 1)) :
    dualSmaleQuotient n (fun k => starRingEnd ℂ (w k)) j =
      starRingEnd ℂ (dualSmaleQuotient n w j) := by
  unfold dualSmaleQuotient
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro m _
  have hfun : (fun k => starRingEnd ℂ (w k) / starRingEnd ℂ (w j)) =
      (fun k => starRingEnd ℂ (w k / w j)) := by
    ext k; exact (map_div₀ (starRingEnd ℂ) (w k) (w j)).symm
  rw [hfun, elemSym_conj, map_mul, map_div₀, map_pow, map_neg, map_one, map_natCast]

lemma elemSym_cast {a b : ℕ} (h : a = b) (v : Fin b → ℂ) (d : ℕ) :
    elemSym a (fun i => v (i.cast h)) d = elemSym b v d := by
  subst h; rfl

/-- Exact elementary symmetric splitting identity for concatenated tuples `Fin.append u z`:
    `e_d(u ‖ z) = ∑_{r=0}^d e_{d - r}(u) * e_r(z)`. -/
theorem elemSym_append (k : ℕ) : ∀ (m : ℕ) (u : Fin k → ℂ) (z : Fin m → ℂ) (d : ℕ),
    elemSym (k + m) (Fin.append u z) d =
      ∑ r ∈ Finset.range (d + 1), elemSym k u (d - r) * elemSym m z r := by
  intro m
  induction m with
  | zero =>
    intro u z d
    have happ : (Fin.append u z : Fin (k + 0) → ℂ) = u := by
      ext i
      change Fin.addCases u z i = u i
      rw [show i = Fin.castAdd 0 i by ext; rfl]
      exact Fin.addCases_left i
    rw [happ, Finset.sum_range_succ']
    simp only [Nat.sub_zero, elemSym_zero_right, mul_one]
    have hrest : ∑ r ∈ Finset.range d, elemSym k u (d - (r + 1)) * elemSym 0 z (r + 1) = 0 := by
      apply Finset.sum_eq_zero; intro r _; simp [elemSym]
    rw [hrest, zero_add]
  | succ m ih =>
    intro u z d
    cases d with
    | zero =>
      simp only [Finset.sum_range_one, Nat.sub_zero, elemSym_zero_right, mul_one]
    | succ d =>
      set z' : Fin m → ℂ := fun i => z i.castSucc
      have hcast_app : (fun i : Fin (k + m) => Fin.append u z i.castSucc) = Fin.append u z' := by
        ext i
        by_cases hik : (i : ℕ) < k
        · have hi1 : i = Fin.castAdd m ⟨i.val, hik⟩ := by ext; rfl
          have hi2 : i.castSucc = Fin.castAdd (m + 1) ⟨i.val, hik⟩ := by ext; rfl
          rw [hi1, hi2]
          change Fin.addCases u z (Fin.castAdd (m + 1) ⟨i.val, hik⟩) =
            Fin.addCases u z' (Fin.castAdd m ⟨i.val, hik⟩)
          rw [Fin.addCases_left, Fin.addCases_left]
        · have hge : k ≤ (i : ℕ) := Nat.le_of_not_lt hik
          have hsub_lt : (i : ℕ) - k < m := by omega
          have hi1 : i = Fin.natAdd k ⟨(i : ℕ) - k, hsub_lt⟩ := by ext; simp; omega
          have hi2 : i.castSucc = Fin.natAdd k (⟨(i : ℕ) - k, hsub_lt⟩ : Fin m).castSucc := by
            ext; simp; omega
          rw [hi1, hi2]
          change Fin.addCases u z (Fin.natAdd k _) = Fin.addCases u z' (Fin.natAdd k _)
          rw [Fin.addCases_right, Fin.addCases_right]
          rfl
      have hlast_app : Fin.append u z (Fin.last (k + m)) = z (Fin.last m) := by
        have hlast_eq : (Fin.last (k + m) : Fin (k + (m + 1))) = Fin.natAdd k (Fin.last m) := by
          ext; simp
        rw [hlast_eq]
        exact Fin.addCases_right (Fin.last m)
      change elemSym (k + m) (fun i => Fin.append u z i.castSucc) (d + 1) +
          Fin.append u z (Fin.last (k + m)) * elemSym (k + m) (fun i => Fin.append u z i.castSucc) d = _
      rw [hcast_app, hlast_app, ih u z' (d + 1), ih u z' d]
      rw [Finset.sum_range_succ' (fun r => elemSym k u (d + 1 - r) * elemSym m z' r) (d + 1)]
      rw [Finset.sum_range_succ' (fun r => elemSym k u (d + 1 - r) * elemSym (m + 1) z r) (d + 1)]
      simp only [Nat.sub_zero, elemSym_zero_right, mul_one]
      have hmid :
          (∑ r ∈ Finset.range (d + 1), elemSym k u (d + 1 - (r + 1)) * elemSym m z' (r + 1)) +
          z (Fin.last m) * (∑ r ∈ Finset.range (d + 1), elemSym k u (d - r) * elemSym m z' r) =
          ∑ r ∈ Finset.range (d + 1), elemSym k u (d + 1 - (r + 1)) * elemSym (m + 1) z (r + 1) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro r _
        have hsub : d + 1 - (r + 1) = d - r := by omega
        rw [hsub]
        change elemSym k u (d - r) * elemSym m z' (r + 1) +
            z (Fin.last m) * (elemSym k u (d - r) * elemSym m z' r) =
          elemSym k u (d - r) * (elemSym m z' (r + 1) + z (Fin.last m) * elemSym m z' r)
        ring
      linear_combination hmid

/-! ### Part 2: Exact All-`(n, k)` Multiaffine Representation & Complex-Combination GWS Closure -/

/-- Concatenate `k` fixed inverse critical points `u` and `m` free points `z` into `Fin (n - 1)`. -/
def appendInvCrits {n k m : ℕ} (hkm : k + m = n - 1) (u : Fin k → ℂ) (z : Fin m → ℂ) :
    Fin (n - 1) → ℂ :=
  fun t => Fin.append u z (t.cast hkm.symm)

/-- Exact symmetric-multiaffine coefficient `c_{i, r}(u)` of `n * Q_i(u ‖ z)` for slot `i : Fin k`
    and degree `r` in the `m` free variables `z`. -/
noncomputable def kvarSlotCoeff (n k : ℕ) (u : Fin k → ℂ) (i : Fin k) (r : ℕ) : ℂ :=
  ((n : ℂ) / (u i) ^ r) *
    ∑ t ∈ Finset.range (k + 1),
      ((-1 : ℂ) ^ (r + t) / ((r + t + 1 : ℕ) : ℂ)) * elemSym k (fun j => u j / u i) t

/-- **EXACT ALL-`(n, k)` MULTIAFFINE REPRESENTATION OF `n * Q_i(u ‖ z)`**:
    For every `n ≥ 2`, `k + m = n - 1`, fixed `u : Fin k → ℂ`, and free `z : Fin m → ℂ`:
      `n * Q_i(u ‖ z) = symMultiaffine m (kvarSlotCoeff n k u i) z`. -/
theorem dualSmaleQuotient_append_eq_symMultiaffine {n k m : ℕ} (hn : 2 ≤ n) (hkm : k + m = n - 1)
    (u : Fin k → ℂ) (z : Fin m → ℂ) (i : Fin k) :
    (n : ℂ) * dualSmaleQuotient n (appendInvCrits hkm u z) ((Fin.castAdd m i).cast hkm) =
      symMultiaffine m (kvarSlotCoeff n k u i) z := by
  have hval_i : appendInvCrits hkm u z ((Fin.castAdd m i).cast hkm) = u i := by
    unfold appendInvCrits
    have hc : ((Fin.castAdd m i).cast hkm).cast hkm.symm = Fin.castAdd m i := by ext; rfl
    rw [hc]
    exact Fin.addCases_left i
  unfold dualSmaleQuotient symMultiaffine
  rw [Finset.mul_sum]
  have hratio : ∀ d : ℕ,
      elemSym (n - 1) (fun j => appendInvCrits hkm u z j / appendInvCrits hkm u z ((Fin.castAdd m i).cast hkm)) d =
      ∑ r ∈ Finset.range (d + 1),
        elemSym k (fun j => u j / u i) (d - r) * (elemSym m z r / (u i) ^ r) := by
    intro d
    rw [hval_i]
    have hfun : (fun j : Fin (n - 1) => appendInvCrits hkm u z j / u i) =
        fun j => (Fin.append (fun a => u a / u i) (fun b => z b / u i)) (j.cast hkm.symm) := by
      ext j
      unfold appendInvCrits
      set x : Fin (k + m) := j.cast hkm.symm
      by_cases hx : (x : ℕ) < k
      · have hx_eq : x = Fin.castAdd m ⟨x.val, hx⟩ := by ext; rfl
        rw [hx_eq]; change Fin.addCases u z (Fin.castAdd m _) / u i = Fin.addCases _ _ (Fin.castAdd m _)
        rw [Fin.addCases_left, Fin.addCases_left]
      · have hsub_lt : (x : ℕ) - k < m := by omega
        have hx_eq : x = Fin.natAdd k ⟨(x : ℕ) - k, hsub_lt⟩ := by ext; simp; omega
        rw [hx_eq]; change Fin.addCases u z (Fin.natAdd k _) / u i = Fin.addCases _ _ (Fin.natAdd k _)
        rw [Fin.addCases_right, Fin.addCases_right]
    rw [hfun, elemSym_cast hkm.symm, elemSym_append]
    apply Finset.sum_congr rfl; intro r _
    congr 1
    have hdiv : (fun b : Fin m => z b / u i) = fun b => z b * (u i)⁻¹ := by
      ext b; rw [div_eq_mul_inv]
    rw [hdiv, elemSym_mul_scale, inv_pow, div_eq_mul_inv]
  simp_rw [hratio]
  have hLHS :
      (∑ d ∈ Finset.range n, (n : ℂ) * (((-1 : ℂ) ^ d / ((d + 1 : ℕ) : ℂ)) *
        ∑ r ∈ Finset.range (d + 1),
          elemSym k (fun j => u j / u i) (d - r) * (elemSym m z r / (u i) ^ r))) =
      ∑ r ∈ Finset.range (m + 1), ∑ t ∈ Finset.range (k + 1),
        (n : ℂ) * (((-1 : ℂ) ^ (r + t) / ((r + t + 1 : ℕ) : ℂ)) *
          (elemSym k (fun j => u j / u i) t * (elemSym m z r / (u i) ^ r))) := by
    have hstep1 :
        (∑ d ∈ Finset.range n, (n : ℂ) * (((-1 : ℂ) ^ d / ((d + 1 : ℕ) : ℂ)) *
          ∑ r ∈ Finset.range (d + 1),
            elemSym k (fun j => u j / u i) (d - r) * (elemSym m z r / (u i) ^ r))) =
        ∑ d ∈ Finset.range n, ∑ r ∈ Finset.range (m + 1),
          if r ≤ d ∧ d - r ≤ k then
            (n : ℂ) * (((-1 : ℂ) ^ d / ((d + 1 : ℕ) : ℂ)) *
              (elemSym k (fun j => u j / u i) (d - r) * (elemSym m z r / (u i) ^ r)))
          else 0 := by
      apply Finset.sum_congr rfl; intro d _
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_filter]
      have hfilt_eq :
          ∑ r ∈ Finset.range (d + 1),
            (n : ℂ) * (((-1 : ℂ) ^ d / ((d + 1 : ℕ) : ℂ)) *
              (elemSym k (fun j => u j / u i) (d - r) * (elemSym m z r / (u i) ^ r))) =
          ∑ r ∈ (Finset.range (d + 1)).filter (fun r => r ≤ m ∧ d - r ≤ k),
            (n : ℂ) * (((-1 : ℂ) ^ d / ((d + 1 : ℕ) : ℂ)) *
              (elemSym k (fun j => u j / u i) (d - r) * (elemSym m z r / (u i) ^ r))) := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro r hr hnot
        simp only [Finset.mem_filter, not_and, not_le] at hnot
        by_cases hrm : r ≤ m
        · have hdk : k < d - r := hnot hr hrm
          rw [elemSym_eq_zero_of_lt k _ (d - r) hdk, zero_mul, mul_zero, mul_zero]
        · have hmr : m < r := Nat.lt_of_not_ge hrm
          rw [elemSym_eq_zero_of_lt m z r hmr, zero_div, mul_zero, mul_zero, mul_zero]
      rw [hfilt_eq]
      apply Finset.sum_congr
      · ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
      · intro r _; rfl
    rw [hstep1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r hr
    have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun t _ => r + t) ?_ ?_ ?_ ?_
    · intro t ht
      have htk : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      simp only [Finset.mem_filter, Finset.mem_range]; omega
    · intro t₁ _ t₂ _ h; omega
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_range] at hd
      exact ⟨d - r, Finset.mem_range.mpr (by omega), by omega⟩
    · intro t _; rw [show r + t - r = t by omega]
  rw [hLHS]
  apply Finset.sum_congr rfl; intro r _
  unfold kvarSlotCoeff
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro t _
  ring

/-- Scaled degree-`m` diagonal polynomial coefficient vector for a complex linear combination
    `∑ i : Fin k, α i * (n * Q_i(u ‖ (R*v, ..., R*v)))`. -/
noncomputable def kvarComboPolyVec (n k m : ℕ) (R : ℝ) (u : Fin k → ℂ) (α : Fin k → ℂ) :
    Fin (m + 1) → ℂ :=
  fun r => (Nat.choose m r.val : ℂ) * (R : ℂ) ^ r.val * ∑ i : Fin k, α i * kvarSlotCoeff n k u i r.val

lemma evalCoeffVec_kvarComboPolyVec (n k m : ℕ) (R : ℝ) (u : Fin k → ℂ) (α : Fin k → ℂ) (v : ℂ) :
    evalCoeffVec (kvarComboPolyVec n k m R u α) v =
      symMultiaffine m (fun r => ∑ i : Fin k, α i * kvarSlotCoeff n k u i r) (fun _ => (R : ℂ) * v) := by
  unfold evalCoeffVec kvarComboPolyVec symMultiaffine
  rw [Fin.sum_univ_eq_sum_range (fun r =>
    ((Nat.choose m r : ℂ) * (R : ℂ) ^ r * ∑ i : Fin k, α i * kvarSlotCoeff n k u i r) * v ^ r) (m + 1)]
  apply Finset.sum_congr rfl; intro r _
  rw [elemSym_const, mul_pow]
  ring

/-- **MASTER ALL-`(n, k)` COMPLEX-COMBINATION GWS CLOSURE THEOREM**:
    Covers 0-var (Stage 1b), 1-var (Stage 1d), 2-var, 3-var, 4-var, ..., `(n - 2)`-var GWS uniformly!
    Given `k + m = n - 1` (`m ≥ 1`), `R > 0`, fixed `u : Fin k → ℂ`, free `z : Fin m → ℂ`
    with `∀ t, ‖z t‖ ≤ R`, and complex weights `α : Fin k → ℂ` with `∑ i, ‖α i‖ ≤ 1`:
    if the single-variable degree-`m` polynomial `evalCoeffVec (kvarComboPolyVec n k m R u α)`
    satisfies `1 < ‖P_α(v)‖` on the closed unit disk `‖v‖ ≤ 1`,
    then there exists `j : Fin (n - 1)` with `1 < ‖n * dualSmaleQuotient n (appendInvCrits hkm u z) j‖`! -/
theorem kvar_gws_combo_exceeds_one {n k m : ℕ} (hn : 2 ≤ n) (hkm : k + m = n - 1) (hm : 1 ≤ m)
    {R : ℝ} (hR : 0 < R) (u : Fin k → ℂ) (z : Fin m → ℂ) (hz : ∀ t : Fin m, ‖z t‖ ≤ R)
    (α : Fin k → ℂ) (hα : ∑ i : Fin k, ‖α i‖ ≤ 1)
    (hdiag : ∀ v : ℂ, ‖v‖ ≤ 1 → 1 < ‖evalCoeffVec (kvarComboPolyVec n k m R u α) v‖) :
    ∃ j : Fin (n - 1), 1 < ‖(n : ℂ) * dualSmaleQuotient n (appendInvCrits hkm u z) j‖ := by
  set c_comb : ℕ → ℂ := fun r => ∑ i : Fin k, α i * kvarSlotCoeff n k u i r
  have hcomb_eq :
      ∑ i : Fin k, α i * ((n : ℂ) * dualSmaleQuotient n (appendInvCrits hkm u z) ((Fin.castAdd m i).cast hkm)) =
      symMultiaffine m c_comb z := by
    simp_rw [dualSmaleQuotient_append_eq_symMultiaffine hn hkm u z]
    unfold symMultiaffine
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r _
    dsimp only [c_comb]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _; ring
  rcases grace_walsh_szego_disk hm hR c_comb z hz with ⟨ζ, hζ, hcoinc⟩
  set v : ℂ := ζ / (R : ℂ)
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hR)
  have hv_le : ‖v‖ ≤ 1 := by
    dsimp only [v]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR)]
    exact (div_le_one hR).mpr hζ
  have hRv : (R : ℂ) * v = ζ := mul_div_cancel₀ ζ hR_ne
  have hnorm_gt : 1 < ‖∑ i : Fin k, α i * ((n : ℂ) * dualSmaleQuotient n (appendInvCrits hkm u z)
      ((Fin.castAdd m i).cast hkm))‖ := by
    rw [hcomb_eq, hcoinc]
    have hdiag_v := hdiag v hv_le
    rw [evalCoeffVec_kvarComboPolyVec, hRv] at hdiag_v
    exact hdiag_v
  by_contra hall_le
  push Not at hall_le
  have hsum_le :
      ‖∑ i : Fin k, α i * ((n : ℂ) * dualSmaleQuotient n (appendInvCrits hkm u z)
        ((Fin.castAdd m i).cast hkm))‖ ≤ 1 := by
    calc ‖∑ i : Fin k, α i * ((n : ℂ) * dualSmaleQuotient n (appendInvCrits hkm u z)
            ((Fin.castAdd m i).cast hkm))‖
        ≤ ∑ i : Fin k, ‖α i * ((n : ℂ) * dualSmaleQuotient n (appendInvCrits hkm u z)
            ((Fin.castAdd m i).cast hkm))‖ := norm_sum_le _ _
      _ = ∑ i : Fin k, ‖α i‖ * ‖(n : ℂ) * dualSmaleQuotient n (appendInvCrits hkm u z)
            ((Fin.castAdd m i).cast hkm)‖ := by
          apply Finset.sum_congr rfl; intro i _; rw [norm_mul]
      _ ≤ ∑ i : Fin k, ‖α i‖ * 1 :=
          Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hall_le _) (norm_nonneg _))
      _ = ∑ i : Fin k, ‖α i‖ := by simp
      _ ≤ 1 := hα
  linarith

/-- Direct Schur-Cohn + Circle SOS specialization of `kvar_gws_combo_exceeds_one`. -/
theorem kvar_gws_combo_of_schur_sos {n k m L : ℕ} (hn : 2 ≤ n) (hkm : k + m = n - 1) (hm : 1 ≤ m)
    {R c : ℝ} (hR : 0 < R) (hc : 1 < c)
    (u : Fin k → ℂ) (z : Fin m → ℂ) (hz : ∀ t : Fin m, ‖z t‖ ≤ R)
    (α : Fin k → ℂ) (hα : ∑ i : Fin k, ‖α i‖ ≤ 1)
    (S : Fin L → ℂ → ℂ)
    (hschur : schurCohnOk (kvarComboPolyVec n k m R u α))
    (hsos : ∀ v : ℂ, ‖v‖ = 1 →
      ‖evalCoeffVec (kvarComboPolyVec n k m R u α) v‖ ^ 2 - c ^ 2 = ∑ r : Fin L, ‖S r v‖ ^ 2) :
    ∃ j : Fin (n - 1), 1 < ‖(n : ℂ) * dualSmaleQuotient n (appendInvCrits hkm u z) j‖ :=
  kvar_gws_combo_exceeds_one hn hkm hm hR u z hz α hα
    (poly_gt_one_on_disk_of_schur_sos _ S hc hschur hsos)

/-- Direct Center-to-Box Homotopy specialization of `kvar_gws_combo_exceeds_one`:
    closes an ENTIRE box around `u_c` using ONE Schur-Cohn check at `u_c` plus a uniform circle
    perturbation bound `ε < c - 1`. -/
theorem kvar_gws_combo_of_center_and_perturbation {n k m : ℕ} (hn : 2 ≤ n) (hkm : k + m = n - 1)
    (hm : 1 ≤ m) {R c ε : ℝ} (hR : 0 < R) (hε : 0 ≤ ε) (hmargin : 1 + ε < c)
    (u_c u : Fin k → ℂ) (z : Fin m → ℂ) (hz : ∀ t : Fin m, ‖z t‖ ≤ R)
    (α : Fin k → ℂ) (hα : ∑ i : Fin k, ‖α i‖ ≤ 1)
    (hschur : schurCohnOk (kvarComboPolyVec n k m R u_c α))
    (hcenter_bdy : ∀ v : ℂ, ‖v‖ = 1 → c ≤ ‖evalCoeffVec (kvarComboPolyVec n k m R u_c α) v‖)
    (hpert_bdy : ∀ v : ℂ, ‖v‖ = 1 →
      ‖evalCoeffVec (kvarComboPolyVec n k m R u α) v -
        evalCoeffVec (kvarComboPolyVec n k m R u_c α) v‖ ≤ ε) :
    ∃ j : Fin (n - 1), 1 < ‖(n : ℂ) * dualSmaleQuotient n (appendInvCrits hkm u z) j‖ :=
  kvar_gws_combo_exceeds_one hn hkm hm hR u z hz α hα
    (poly_gt_one_of_center_and_perturbation _ _ hε hmargin hschur hcenter_bdy hpert_bdy)

/-! ### Part 3: Degree-11 Normalization, Conjugation, Sorting & Stage-0 (`δ = 1/5`) Reductions -/

/-- Helper: every `w : Fin 10 → ℂ` with `∀ j, w j ≠ 0` can be scaled and permuted to `w'` with
    `w' 0 = 1`, `∀ j, w' j ≠ 0 ∧ ‖w' j‖ ≤ 1`, preserving all `‖11 * Q_j‖` values up to permutation
    and preserving constancy. -/
private lemma normalize_max_modulus_11 (w : Fin 10 → ℂ) (hw : ∀ j, w j ≠ 0) :
    ∃ (w' : Fin 10 → ℂ) (σ : Equiv.Perm (Fin 10)) (c : ℂ),
      c ≠ 0 ∧
      w' 0 = 1 ∧
      (∀ j : Fin 10, w' j ≠ 0 ∧ ‖w' j‖ ≤ 1) ∧
      (∀ j : Fin 10, w' j = c * w (σ j)) ∧
      (∀ j : Fin 10, dualSmaleQuotient 11 w' j = dualSmaleQuotient 11 w (σ j)) := by
  rcases Finset.exists_max_image (Finset.univ : Finset (Fin 10)) (fun j => ‖w j‖)
      ⟨0, Finset.mem_univ 0⟩ with ⟨jmax, _, hmax⟩
  set c : ℂ := (w jmax)⁻¹
  have hc : c ≠ 0 := inv_ne_zero (hw jmax)
  set σ : Equiv.Perm (Fin 10) := Equiv.swap 0 jmax
  let w' : Fin 10 → ℂ := fun k => c * w (σ k)
  refine ⟨w', σ, c, hc, ?_, ?_, fun _ => rfl, ?_⟩
  · dsimp only [w', σ, c]; simp [inv_mul_cancel₀ (hw jmax)]
  · intro j
    refine ⟨mul_ne_zero hc (hw (σ j)), ?_⟩
    dsimp only [w', c]
    rw [norm_mul, norm_inv]
    have hpos : 0 < ‖w jmax‖ := norm_pos_iff.mpr (hw jmax)
    rw [inv_mul_eq_div, div_le_one hpos]
    exact hmax (σ j) (Finset.mem_univ _)
  · intro j
    dsimp only [w']
    rw [dualSmaleQuotient_scale (fun k => w (σ k)) j hc, dualSmaleQuotient_comp_equiv]

/-- Helper: lift any permutation + optional conjugation back to the original tuple `w`. -/
private lemma lift_conj_strict {w : Fin 10 → ℂ} (hconj : ∃ j : Fin 10,
    1 < ‖(11 : ℂ) * dualSmaleQuotient 11 (fun k => starRingEnd ℂ (w k)) j‖) :
    ∃ j : Fin 10, 1 < ‖(11 : ℂ) * dualSmaleQuotient 11 w j‖ := by
  rcases hconj with ⟨j, hj⟩
  refine ⟨j, ?_⟩
  rw [dualSmaleQuotient_conj, norm_mul, Complex.norm_conj] at hj
  simpa [norm_mul] using hj

/-- Helper: build a permutation of `Fin 10` fixing `0` and `1` that sorts indices `2..9`
    in nondecreasing order of `f : Fin 10 → ℝ`. -/
private lemma exists_perm_fix01_sort29 (f : Fin 10 → ℝ) :
    ∃ τ : Equiv.Perm (Fin 10), τ 0 = 0 ∧ τ 1 = 1 ∧
      ∀ i j : Fin 10, 2 ≤ i.val → i.val ≤ j.val → f (τ i) ≤ f (τ j) := by
  let tail : Fin 8 → Fin 10 := fun k => ⟨k.val + 2, by omega⟩
  let g : Fin 8 → ℝ := fun k => f (tail k)
  let p : Equiv.Perm (Fin 8) := Tuple.sort g
  have hmono : Monotone (g ∘ p) := Tuple.monotone_sort g
  let toFun : Fin 10 → Fin 10 := fun x =>
    if hx : x.val < 2 then x else tail (p ⟨x.val - 2, by omega⟩)
  let invFun : Fin 10 → Fin 10 := fun x =>
    if hx : x.val < 2 then x else tail (p.symm ⟨x.val - 2, by omega⟩)
  have hleft : Function.LeftInverse invFun toFun := by
    intro x
    dsimp only [toFun, invFun]
    by_cases hx : x.val < 2
    · simp [hx]
    · simp only [hx, ↓reduceDIte]
      have hge : ¬ (tail (p ⟨x.val - 2, by omega⟩)).val < 2 := by dsimp only [tail]; omega
      simp only [hge, ↓reduceDIte]
      have hsub : (⟨(tail (p ⟨x.val - 2, by omega⟩)).val - 2, by dsimp only [tail]; omega⟩ : Fin 8) =
          p ⟨x.val - 2, by omega⟩ := by ext; dsimp only [tail]; omega
      rw [hsub, Equiv.symm_apply_apply]
      ext; dsimp only [tail]; omega
  have hright : Function.RightInverse invFun toFun := by
    intro x
    dsimp only [toFun, invFun]
    by_cases hx : x.val < 2
    · simp [hx]
    · simp only [hx, ↓reduceDIte]
      have hge : ¬ (tail (p.symm ⟨x.val - 2, by omega⟩)).val < 2 := by dsimp only [tail]; omega
      simp only [hge, ↓reduceDIte]
      have hsub : (⟨(tail (p.symm ⟨x.val - 2, by omega⟩)).val - 2, by dsimp only [tail]; omega⟩ : Fin 8) =
          p.symm ⟨x.val - 2, by omega⟩ := by ext; dsimp only [tail]; omega
      rw [hsub, Equiv.apply_symm_apply]
      ext; dsimp only [tail]; omega
  refine ⟨⟨toFun, invFun, hleft, hright⟩, ?_, ?_, ?_⟩
  · change toFun 0 = 0; simp [toFun]
  · change toFun 1 = 1; simp [toFun]
  · intro i j hi hij
    have hi' : ¬ i.val < 2 := by omega
    have hj' : ¬ j.val < 2 := by omega
    change f (toFun i) ≤ f (toFun j)
    dsimp only [toFun]
    simp only [hi', hj', ↓reduceDIte]
    have hle : (⟨i.val - 2, by omega⟩ : Fin 8) ≤ ⟨j.val - 2, by omega⟩ := by
      show i.val - 2 ≤ j.val - 2; omega
    exact hmono hle

/-- Helper: build a permutation of `Fin 10` fixing `0` that sorts indices `1..9`
    in nondecreasing order of `f : Fin 10 → ℝ`. -/
private lemma exists_perm_fix0_sort19 (f : Fin 10 → ℝ) :
    ∃ τ : Equiv.Perm (Fin 10), τ 0 = 0 ∧
      ∀ i j : Fin 10, 1 ≤ i.val → i.val ≤ j.val → f (τ i) ≤ f (τ j) := by
  let tail : Fin 9 → Fin 10 := fun k => ⟨k.val + 1, by omega⟩
  let g : Fin 9 → ℝ := fun k => f (tail k)
  let p : Equiv.Perm (Fin 9) := Tuple.sort g
  have hmono : Monotone (g ∘ p) := Tuple.monotone_sort g
  let toFun : Fin 10 → Fin 10 := fun x =>
    if hx : x.val < 1 then x else tail (p ⟨x.val - 1, by omega⟩)
  let invFun : Fin 10 → Fin 10 := fun x =>
    if hx : x.val < 1 then x else tail (p.symm ⟨x.val - 1, by omega⟩)
  have hleft : Function.LeftInverse invFun toFun := by
    intro x
    dsimp only [toFun, invFun]
    by_cases hx : x.val < 1
    · simp [hx]
    · simp only [hx, ↓reduceDIte]
      have hge : ¬ (tail (p ⟨x.val - 1, by omega⟩)).val < 1 := by dsimp only [tail]; omega
      simp only [hge, ↓reduceDIte]
      have hsub : (⟨(tail (p ⟨x.val - 1, by omega⟩)).val - 1, by dsimp only [tail]; omega⟩ : Fin 9) =
          p ⟨x.val - 1, by omega⟩ := by ext; dsimp only [tail]; omega
      rw [hsub, Equiv.symm_apply_apply]
      ext; dsimp only [tail]; omega
  have hright : Function.RightInverse invFun toFun := by
    intro x
    dsimp only [toFun, invFun]
    by_cases hx : x.val < 1
    · simp [hx]
    · simp only [hx, ↓reduceDIte]
      have hge : ¬ (tail (p.symm ⟨x.val - 1, by omega⟩)).val < 1 := by dsimp only [tail]; omega
      simp only [hge, ↓reduceDIte]
      have hsub : (⟨(tail (p.symm ⟨x.val - 1, by omega⟩)).val - 1, by dsimp only [tail]; omega⟩ : Fin 9) =
          p.symm ⟨x.val - 1, by omega⟩ := by ext; dsimp only [tail]; omega
      rw [hsub, Equiv.apply_symm_apply]
      ext; dsimp only [tail]; omega
  refine ⟨⟨toFun, invFun, hleft, hright⟩, ?_, ?_⟩
  · change toFun 0 = 0; simp [toFun]
  · intro i j hi hij
    have hi' : ¬ i.val < 1 := by omega
    have hj' : ¬ j.val < 1 := by omega
    change f (toFun i) ≤ f (toFun j)
    dsimp only [toFun]
    simp only [hi', hj', ↓reduceDIte]
    have hle : (⟨i.val - 1, by omega⟩ : Fin 9) ≤ ⟨j.val - 1, by omega⟩ := by
      show i.val - 1 ≤ j.val - 1; omega
    exact hmono hle

/-- **DEGREE-11 MASTER REDUCTION (ORDERING C — STAGE-0 EXCLUDED AT `w 1`, `w 2..w 9` MODULUS SORTED)**:
    To prove the full Degree-11 Dual Smale Mean Value Conjecture (with strict uniqueness) for EVERY
    literal polynomial `P : ℂ[X]` (`P.natDegree = 11`, `P(0) = 0`, `P'(0) = 1`), it suffices to prove
    `∃ j, 1 < ‖11 * Q_j(w)‖` for all `w : Fin 10 → ℂ` with:
      - `w 0 = 1`, `∀ j, w j ≠ 0 ∧ ‖w j‖ ≤ 1`,
      - `1 / 5 < ‖w 1 - 1‖` (zero-box Stage-0 ball `δ = 1/5` already eliminated!),
      - `0 ≤ (w 1).im` (upper half-disk symmetry),
      - `‖w 2‖ ≤ ‖w 3‖ ≤ ... ≤ ‖w 9‖ ≤ 1`. -/
theorem dual_smale_11_reduce_to_outside_stage0
    (houter : ∀ w : Fin 10 → ℂ,
      w 0 = 1 →
      (∀ j : Fin 10, w j ≠ 0 ∧ ‖w j‖ ≤ 1) →
      (1 / 5 : ℝ) < ‖w 1 - 1‖ →
      0 ≤ (w 1).im →
      (∀ i j : Fin 10, 2 ≤ i.val → i.val ≤ j.val → ‖w i‖ ≤ ‖w j‖) →
      ∃ j : Fin 10, 1 < ‖(11 : ℂ) * dualSmaleQuotient 11 w j‖)
    (P : ℂ[X]) (hdeg : P.natDegree = 11) (hP0 : P.eval 0 = 0) (hP'0 : (derivative P).eval 0 = 1) :
    (∃ ζ : ℂ, (derivative P).eval ζ = 0 ∧ (1 : ℝ) / 11 < ‖P.eval ζ / ζ‖) ∨
      (∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, P.eval z = (1 - (1 - c * z) ^ 11) / (11 * c)) := by
  rcases exists_invCrits_representation (n := 11) (by omega) P hdeg hP0 hP'0 with ⟨w, hw, hP, _⟩
  rcases normalize_max_modulus_11 w hw with ⟨w₁, σ, c, hc, hw₁0, hw₁_disk, hw₁_eq, hQ₁⟩
  -- Helper to lift a strict witness on `w₁` directly to `P`:
  have lift_w₁ : (∃ j : Fin 10, 1 < ‖(11 : ℂ) * dualSmaleQuotient 11 w₁ j‖) →
      ∃ ζ : ℂ, (derivative P).eval ζ = 0 ∧ (1 : ℝ) / 11 < ‖P.eval ζ / ζ‖ := by
    rintro ⟨j, hj⟩
    rw [hQ₁ j] at hj
    refine ⟨(w (σ j))⁻¹, ?_, ?_⟩
    · rw [hP]; exact is_critical_point_inv (by omega) w (σ j) (hw (σ j))
    · rw [hP, eval_div_eq_dualSmaleQuotient w (σ j) (hw (σ j))]
      rw [norm_mul, Complex.norm_ofNat] at hj
      linarith
  by_cases hstage0 : ∀ j : Fin 10, ‖w₁ j - 1‖ ≤ 1 / 5
  · -- Closed in ZERO boxes by `degree11_stage0_unit_disk_ball`!
    rcases degree11_stage0_unit_disk_ball w₁ hw₁0 (fun j => (hw₁_disk j).2) hstage0 with hstrict | hconst
    · exact Or.inl (lift_w₁ hstrict)
    · right
      refine ⟨c⁻¹, inv_ne_zero hc, fun z => ?_⟩
      have hw_const : w = fun _ => c⁻¹ := by
        funext k
        have hk := hw₁_eq (σ.symm k)
        rw [hconst (σ.symm k), Equiv.apply_symm_apply] at hk
        have : w k = c⁻¹ * 1 := by
          calc w k = c⁻¹ * (c * w k) := by rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
            _ = c⁻¹ * 1 := by rw [← hk]
        simpa using this
      rw [hP, hw_const]
      exact polyFromInvCrits_const_eval (n := 11) (by omega) c⁻¹ (inv_ne_zero hc) z
  · -- At least one entry lies outside `D(1, 1/5)` — swap it to slot `1`, sort `2..9`, conjugate!
    left
    push Not at hstage0
    rcases hstage0 with ⟨j₁, hj₁⟩
    have hj₁_ne0 : j₁ ≠ 0 := by intro h0; subst h0; rw [hw₁0, sub_self, norm_zero] at hj₁; linarith
    set π₁ : Equiv.Perm (Fin 10) := Equiv.swap 1 j₁
    set w₂ : Fin 10 → ℂ := fun k => w₁ (π₁ k)
    have hw₂0 : w₂ 0 = 1 := by
      dsimp only [w₂, π₁]
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm hj₁_ne0)]
      exact hw₁0
    have hw₂1 : (1 / 5 : ℝ) < ‖w₂ 1 - 1‖ := by dsimp only [w₂, π₁]; simpa using hj₁
    rcases exists_perm_fix01_sort29 (fun k => ‖w₂ k‖) with ⟨τ, hτ0, hτ1, hτ_sort⟩
    set w₃ : Fin 10 → ℂ := fun k => w₂ (τ k)
    have hw₃0 : w₃ 0 = 1 := by dsimp only [w₃]; rw [hτ0]; exact hw₂0
    have hw₃1 : (1 / 5 : ℝ) < ‖w₃ 1 - 1‖ := by dsimp only [w₃]; rw [hτ1]; exact hw₂1
    have hw₃_disk : ∀ j : Fin 10, w₃ j ≠ 0 ∧ ‖w₃ j‖ ≤ 1 := fun j => hw₁_disk (π₁ (τ j))
    have hw₃_strict : ∃ j : Fin 10, 1 < ‖(11 : ℂ) * dualSmaleQuotient 11 w₃ j‖ := by
      by_cases him : 0 ≤ (w₃ 1).im
      · exact houter w₃ hw₃0 hw₃_disk hw₃1 him hτ_sort
      · apply lift_conj_strict
        refine houter (fun k => starRingEnd ℂ (w₃ k)) (by simp [hw₃0]) ?_ ?_ ?_ ?_
        · intro j; exact ⟨(map_ne_zero _).mpr (hw₃_disk j).1, by simpa using (hw₃_disk j).2⟩
        · have hsub : starRingEnd ℂ (w₃ 1) - 1 = starRingEnd ℂ (w₃ 1 - 1) := by simp
          rw [hsub, Complex.norm_conj]; exact hw₃1
        · simp only [Complex.conj_im]; linarith
        · intro i j hi hij; simp only [Complex.norm_conj]; exact hτ_sort i j hi hij
    rcases hw₃_strict with ⟨j, hj⟩
    apply lift_w₁
    refine ⟨π₁ (τ j), ?_⟩
    have hQeq : dualSmaleQuotient 11 w₃ j = dualSmaleQuotient 11 w₁ (π₁ (τ j)) := by
      dsimp only [w₃, w₂]
      rw [dualSmaleQuotient_comp_equiv w₂ τ j, dualSmaleQuotient_comp_equiv w₁ π₁ (τ j)]
    rwa [← hQeq]

/-- **DEGREE-11 MASTER REDUCTION (ORDERING B — FULL MODULUS SORTED `w 1..w 9` + STAGE-0 WITNESS)**:
    To prove the full Degree-11 Dual Smale Conjecture (with strict uniqueness) for every literal
    `P : ℂ[X]`, it suffices to prove `∃ j, 1 < ‖11 * Q_j(w)‖` for all `w : Fin 10 → ℂ` with:
      - `w 0 = 1`, `∀ j, w j ≠ 0 ∧ ‖w j‖ ≤ 1`,
      - `0 ≤ (w 1).im`,
      - `‖w 1‖ ≤ ‖w 2‖ ≤ ... ≤ ‖w 9‖ ≤ 1`,
      - `∃ j : Fin 10, 1 / 5 < ‖w j - 1‖` (zero-box Stage-0 ball `δ = 1/5` already eliminated!). -/
theorem dual_smale_11_reduce_to_modulus_sorted
    (houter : ∀ w : Fin 10 → ℂ,
      w 0 = 1 →
      (∀ j : Fin 10, w j ≠ 0 ∧ ‖w j‖ ≤ 1) →
      0 ≤ (w 1).im →
      (∀ i j : Fin 10, 1 ≤ i.val → i.val ≤ j.val → ‖w i‖ ≤ ‖w j‖) →
      (∃ j : Fin 10, (1 / 5 : ℝ) < ‖w j - 1‖) →
      ∃ j : Fin 10, 1 < ‖(11 : ℂ) * dualSmaleQuotient 11 w j‖)
    (P : ℂ[X]) (hdeg : P.natDegree = 11) (hP0 : P.eval 0 = 0) (hP'0 : (derivative P).eval 0 = 1) :
    (∃ ζ : ℂ, (derivative P).eval ζ = 0 ∧ (1 : ℝ) / 11 < ‖P.eval ζ / ζ‖) ∨
      (∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, P.eval z = (1 - (1 - c * z) ^ 11) / (11 * c)) := by
  rcases exists_invCrits_representation (n := 11) (by omega) P hdeg hP0 hP'0 with ⟨w, hw, hP, _⟩
  rcases normalize_max_modulus_11 w hw with ⟨w₁, σ, c, hc, hw₁0, hw₁_disk, hw₁_eq, hQ₁⟩
  have lift_w₁ : (∃ j : Fin 10, 1 < ‖(11 : ℂ) * dualSmaleQuotient 11 w₁ j‖) →
      ∃ ζ : ℂ, (derivative P).eval ζ = 0 ∧ (1 : ℝ) / 11 < ‖P.eval ζ / ζ‖ := by
    rintro ⟨j, hj⟩
    rw [hQ₁ j] at hj
    refine ⟨(w (σ j))⁻¹, ?_, ?_⟩
    · rw [hP]; exact is_critical_point_inv (by omega) w (σ j) (hw (σ j))
    · rw [hP, eval_div_eq_dualSmaleQuotient w (σ j) (hw (σ j))]
      rw [norm_mul, Complex.norm_ofNat] at hj
      linarith
  by_cases hstage0 : ∀ j : Fin 10, ‖w₁ j - 1‖ ≤ 1 / 5
  · rcases degree11_stage0_unit_disk_ball w₁ hw₁0 (fun j => (hw₁_disk j).2) hstage0 with hstrict | hconst
    · exact Or.inl (lift_w₁ hstrict)
    · right
      refine ⟨c⁻¹, inv_ne_zero hc, fun z => ?_⟩
      have hw_const : w = fun _ => c⁻¹ := by
        funext k
        have hk := hw₁_eq (σ.symm k)
        rw [hconst (σ.symm k), Equiv.apply_symm_apply] at hk
        have : w k = c⁻¹ * 1 := by
          calc w k = c⁻¹ * (c * w k) := by rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
            _ = c⁻¹ * 1 := by rw [← hk]
        simpa using this
      rw [hP, hw_const]
      exact polyFromInvCrits_const_eval (n := 11) (by omega) c⁻¹ (inv_ne_zero hc) z
  · left
    push Not at hstage0
    rcases hstage0 with ⟨j₁, hj₁⟩
    rcases exists_perm_fix0_sort19 (fun k => ‖w₁ k‖) with ⟨τ, hτ0, hτ_sort⟩
    set w₂ : Fin 10 → ℂ := fun k => w₁ (τ k)
    have hw₂0 : w₂ 0 = 1 := by dsimp only [w₂]; rw [hτ0]; exact hw₁0
    have hw₂_disk : ∀ j : Fin 10, w₂ j ≠ 0 ∧ ‖w₂ j‖ ≤ 1 := fun j => hw₁_disk (τ j)
    have hw₂_wit : ∃ j : Fin 10, (1 / 5 : ℝ) < ‖w₂ j - 1‖ :=
      ⟨τ.symm j₁, by dsimp only [w₂]; simpa using hj₁⟩
    have hw₂_strict : ∃ j : Fin 10, 1 < ‖(11 : ℂ) * dualSmaleQuotient 11 w₂ j‖ := by
      by_cases him : 0 ≤ (w₂ 1).im
      · exact houter w₂ hw₂0 hw₂_disk him hτ_sort hw₂_wit
      · apply lift_conj_strict
        refine houter (fun k => starRingEnd ℂ (w₂ k)) (by simp [hw₂0]) ?_ ?_ ?_ ?_
        · intro j; exact ⟨(map_ne_zero _).mpr (hw₂_disk j).1, by simpa using (hw₂_disk j).2⟩
        · simp only [Complex.conj_im]; linarith
        · intro i j hi hij; simp only [Complex.norm_conj]; exact hτ_sort i j hi hij
        · rcases hw₂_wit with ⟨jw, hjw⟩
          refine ⟨jw, ?_⟩
          have hsub : starRingEnd ℂ (w₂ jw) - 1 = starRingEnd ℂ (w₂ jw - 1) := by simp
          rw [hsub, Complex.norm_conj]; exact hjw
    rcases hw₂_strict with ⟨j, hj⟩
    apply lift_w₁
    refine ⟨τ j, ?_⟩
    have hQeq : dualSmaleQuotient 11 w₂ j = dualSmaleQuotient 11 w₁ (τ j) :=
      dualSmaleQuotient_comp_equiv w₁ τ j
    rwa [← hQeq]

/-- **DEGREE-11 MASTER REDUCTION (ORDERING A — MAX DISTANCE FROM `1` AT `w 1`)**:
    To prove the full Degree-11 Dual Smale Conjecture (with strict uniqueness) for every literal
    `P : ℂ[X]`, it suffices to prove `∃ j, 1 < ‖11 * Q_j(w)‖` for all `w : Fin 10 → ℂ` with:
      - `w 0 = 1`, `∀ j, w j ≠ 0 ∧ ‖w j‖ ≤ 1`,
      - `1 / 5 < ‖w 1 - 1‖` AND `∀ j, ‖w j - 1‖ ≤ ‖w 1 - 1‖`,
      - `0 ≤ (w 1).im`. -/
theorem dual_smale_11_reduce_to_max_dist1
    (houter : ∀ w : Fin 10 → ℂ,
      w 0 = 1 →
      (∀ j : Fin 10, w j ≠ 0 ∧ ‖w j‖ ≤ 1) →
      (1 / 5 : ℝ) < ‖w 1 - 1‖ →
      (∀ j : Fin 10, ‖w j - 1‖ ≤ ‖w 1 - 1‖) →
      0 ≤ (w 1).im →
      ∃ j : Fin 10, 1 < ‖(11 : ℂ) * dualSmaleQuotient 11 w j‖)
    (P : ℂ[X]) (hdeg : P.natDegree = 11) (hP0 : P.eval 0 = 0) (hP'0 : (derivative P).eval 0 = 1) :
    (∃ ζ : ℂ, (derivative P).eval ζ = 0 ∧ (1 : ℝ) / 11 < ‖P.eval ζ / ζ‖) ∨
      (∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, P.eval z = (1 - (1 - c * z) ^ 11) / (11 * c)) := by
  rcases exists_invCrits_representation (n := 11) (by omega) P hdeg hP0 hP'0 with ⟨w, hw, hP, _⟩
  rcases normalize_max_modulus_11 w hw with ⟨w₁, σ, c, hc, hw₁0, hw₁_disk, hw₁_eq, hQ₁⟩
  have lift_w₁ : (∃ j : Fin 10, 1 < ‖(11 : ℂ) * dualSmaleQuotient 11 w₁ j‖) →
      ∃ ζ : ℂ, (derivative P).eval ζ = 0 ∧ (1 : ℝ) / 11 < ‖P.eval ζ / ζ‖ := by
    rintro ⟨j, hj⟩
    rw [hQ₁ j] at hj
    refine ⟨(w (σ j))⁻¹, ?_, ?_⟩
    · rw [hP]; exact is_critical_point_inv (by omega) w (σ j) (hw (σ j))
    · rw [hP, eval_div_eq_dualSmaleQuotient w (σ j) (hw (σ j))]
      rw [norm_mul, Complex.norm_ofNat] at hj
      linarith
  by_cases hstage0 : ∀ j : Fin 10, ‖w₁ j - 1‖ ≤ 1 / 5
  · rcases degree11_stage0_unit_disk_ball w₁ hw₁0 (fun j => (hw₁_disk j).2) hstage0 with hstrict | hconst
    · exact Or.inl (lift_w₁ hstrict)
    · right
      refine ⟨c⁻¹, inv_ne_zero hc, fun z => ?_⟩
      have hw_const : w = fun _ => c⁻¹ := by
        funext k
        have hk := hw₁_eq (σ.symm k)
        rw [hconst (σ.symm k), Equiv.apply_symm_apply] at hk
        have : w k = c⁻¹ * 1 := by
          calc w k = c⁻¹ * (c * w k) := by rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
            _ = c⁻¹ * 1 := by rw [← hk]
        simpa using this
      rw [hP, hw_const]
      exact polyFromInvCrits_const_eval (n := 11) (by omega) c⁻¹ (inv_ne_zero hc) z
  · left
    push Not at hstage0
    rcases hstage0 with ⟨j₀, hj₀⟩
    rcases Finset.exists_max_image (Finset.univ : Finset (Fin 10)) (fun j => ‖w₁ j - 1‖)
        ⟨0, Finset.mem_univ 0⟩ with ⟨jmax, _, hmax⟩
    have hjmax_gt : (1 / 5 : ℝ) < ‖w₁ jmax - 1‖ := lt_of_lt_of_le hj₀ (hmax j₀ (Finset.mem_univ _))
    have hjmax_ne0 : jmax ≠ 0 := by
      intro h0; subst h0; rw [hw₁0, sub_self, norm_zero] at hjmax_gt; linarith
    set π : Equiv.Perm (Fin 10) := Equiv.swap 1 jmax
    set w₂ : Fin 10 → ℂ := fun k => w₁ (π k)
    have hw₂0 : w₂ 0 = 1 := by
      dsimp only [w₂, π]; rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm hjmax_ne0)]; exact hw₁0
    have hw₂1 : (1 / 5 : ℝ) < ‖w₂ 1 - 1‖ := by dsimp only [w₂, π]; simpa using hjmax_gt
    have hw₂_max : ∀ j : Fin 10, ‖w₂ j - 1‖ ≤ ‖w₂ 1 - 1‖ := by
      intro j; dsimp only [w₂, π]; simp only [Equiv.swap_apply_left]; exact hmax (π j) (Finset.mem_univ _)
    have hw₂_disk : ∀ j : Fin 10, w₂ j ≠ 0 ∧ ‖w₂ j‖ ≤ 1 := fun j => hw₁_disk (π j)
    have hw₂_strict : ∃ j : Fin 10, 1 < ‖(11 : ℂ) * dualSmaleQuotient 11 w₂ j‖ := by
      by_cases him : 0 ≤ (w₂ 1).im
      · exact houter w₂ hw₂0 hw₂_disk hw₂1 hw₂_max him
      · apply lift_conj_strict
        refine houter (fun k => starRingEnd ℂ (w₂ k)) (by simp [hw₂0]) ?_ ?_ ?_ ?_
        · intro j; exact ⟨(map_ne_zero _).mpr (hw₂_disk j).1, by simpa using (hw₂_disk j).2⟩
        · have hsub : starRingEnd ℂ (w₂ 1) - 1 = starRingEnd ℂ (w₂ 1 - 1) := by simp
          rw [hsub, Complex.norm_conj]; exact hw₂1
        · intro j
          have hs1 : starRingEnd ℂ (w₂ j) - 1 = starRingEnd ℂ (w₂ j - 1) := by simp
          have hs2 : starRingEnd ℂ (w₂ 1) - 1 = starRingEnd ℂ (w₂ 1 - 1) := by simp
          rw [hs1, hs2, Complex.norm_conj, Complex.norm_conj]
          exact hw₂_max j
        · simp only [Complex.conj_im]; linarith
    rcases hw₂_strict with ⟨j, hj⟩
    apply lift_w₁
    refine ⟨π j, ?_⟩
    have hQeq : dualSmaleQuotient 11 w₂ j = dualSmaleQuotient 11 w₁ (π j) :=
      dualSmaleQuotient_comp_equiv w₁ π j
    rwa [← hQeq]

end DualSmale11
