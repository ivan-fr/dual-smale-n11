/-
  DualSmale11/ProofTree.lean

  Master end-to-end Pure-Kernel Lean 4.36.0 bridge connecting literal degree-11 polynomials
  `P : ℂ[X]` to the exact adaptive stereographic `PolarBox` branch-and-bound + `r_cut` drop
  + GWS / Schur-Cohn-Fujiwara / Exterior Laguerre Polar SOS proof tree used by `rust/`.

  Provides:
    1. Exact descending-modulus Degree-11 reductions matching Rust 1-to-1:
       - `dual_smale_11_reduce_orderingC_desc` (`1/5 < ‖w 1 - 1‖`, `0 ≤ (w 1).im`, `‖w 2‖ ≥ ... ≥ ‖w 9‖`).
       - `dual_smale_11_reduce_orderingB_desc` (`0 ≤ (w 1).im`, `‖w 1‖ ≥ ‖w 2‖ ≥ ... ≥ ‖w 9‖`, `∃ j, 1/5 < ‖w j - 1‖`).
    2. Exact `r_cut` radial-partition & `(k → k+1)` quadrant-drop soundness (`radial_cut_or_drop_desc`),
       automatically preserving the descending tail modulus invariant `∀ t', ‖z' t'‖ ≤ ‖w_next‖`.
    3. Compositional `BoxNodeClosed` soundness rules matching every branch of `rust/src/main.rs`:
       - `of_splitR`, `of_splitT` (radial & angular bisection),
       - `of_empty_order`, `of_clip_rHi`, `of_tighten_R` (ordering prune, radius clipping & `r_max`),
       - `of_rcut_drop` (adaptive `r_cut` + 4-quadrant drop),
       - `of_stage0_w1_prune` (Ordering C Stage-0 ball pruning `‖B₀.center - 1‖ + B₀.radius ≤ 1/5`),
       - `of_gws_combo` (GWS linear-combination + Schur-Cohn leaf),
       - `of_polar_schur_sos` (ordinary & exterior Laguerre polar Schur-Cohn-Fujiwara SOS leaf).
    4. End-to-end literal-polynomial assembly theorems:
       - `dual_smale_11_of_orderingC_polarCover`,
       - `dual_smale_11_of_orderingB_polarCover`.
-/

import DualSmale11.PolarBox
import DualSmale11.SchurFujiwaraSOS
import Mathlib.Tactic

open scoped BigOperators
open Polynomial Complex

namespace DualSmale11

/-! ### Part 1: Descending-Modulus Degree-11 Master Reductions (Exact Match with Rust) -/

/-- Exact reversal permutation on `Fin 10` fixing `0` and reversing `1..9` (`k ↦ 10 - k`). -/
private def revPerm19 : Equiv.Perm (Fin 10) where
  toFun x := if h : x.val = 0 then 0 else ⟨10 - x.val, by omega⟩
  invFun x := if h : x.val = 0 then 0 else ⟨10 - x.val, by omega⟩
  left_inv x := by
    by_cases h : x.val = 0
    · simp [h]; exact Fin.ext h.symm
    · have h1 : ¬ (10 - x.val = 0) := by omega
      simp only [h, ↓reduceDIte, h1]
      ext; dsimp; omega
  right_inv x := by
    by_cases h : x.val = 0
    · simp [h]; exact Fin.ext h.symm
    · have h1 : ¬ (10 - x.val = 0) := by omega
      simp only [h, ↓reduceDIte, h1]
      ext; dsimp; omega

/-- Exact reversal permutation on `Fin 10` fixing `0, 1` and reversing `2..9` (`k ↦ 11 - k`). -/
private def revPerm29 : Equiv.Perm (Fin 10) where
  toFun x := if h : x.val < 2 then x else ⟨11 - x.val, by omega⟩
  invFun x := if h : x.val < 2 then x else ⟨11 - x.val, by omega⟩
  left_inv x := by
    by_cases h : x.val < 2
    · simp [h]
    · have h1 : ¬ (11 - x.val < 2) := by omega
      simp only [h, ↓reduceDIte, h1]
      ext; dsimp; omega
  right_inv x := by
    by_cases h : x.val < 2
    · simp [h]
    · have h1 : ¬ (11 - x.val < 2) := by omega
      simp only [h, ↓reduceDIte, h1]
      ext; dsimp; omega

/-- Conjugation preserves strict witnesses `∃ j, 1 < ‖11 * Q_j(w)‖`. -/
private lemma lift_conj_strict_11 {w : Fin 10 → ℂ}
    (h : ∃ j : Fin 10, 1 < ‖(11 : ℂ) * dualSmaleQuotient 11 (fun k => starRingEnd ℂ (w k)) j‖) :
    ∃ j : Fin 10, 1 < ‖(11 : ℂ) * dualSmaleQuotient 11 w j‖ := by
  rcases h with ⟨j, hj⟩
  refine ⟨j, ?_⟩
  have hQ : dualSmaleQuotient 11 (fun k => starRingEnd ℂ (w k)) j =
      starRingEnd ℂ (dualSmaleQuotient 11 w j) := by
    unfold dualSmaleQuotient
    rw [map_sum]
    apply Finset.sum_congr rfl; intro r _
    have hfun : (fun k : Fin 10 => starRingEnd ℂ (w k) / starRingEnd ℂ (w j)) =
        (fun k : Fin 10 => starRingEnd ℂ (w k / w j)) := by
      funext k; exact (map_div₀ (starRingEnd ℂ) (w k) (w j)).symm
    have hgen : ∀ (m : ℕ) (v : Fin m → ℂ) (s : ℕ),
        elemSym m (fun k => starRingEnd ℂ (v k)) s = starRingEnd ℂ (elemSym m v s) := by
      intro m
      induction m with
      | zero => intro v s; cases s <;> simp [elemSym]
      | succ m ih =>
        intro v s
        cases s with
        | zero => simp [elemSym]
        | succ s =>
          change elemSym m (fun k => starRingEnd ℂ (v k.castSucc)) (s + 1) +
              starRingEnd ℂ (v (Fin.last m)) * elemSym m (fun k => starRingEnd ℂ (v k.castSucc)) s =
            starRingEnd ℂ (elemSym m (fun k => v k.castSucc) (s + 1) +
              v (Fin.last m) * elemSym m (fun k => v k.castSucc) s)
          rw [ih, ih, map_add, map_mul]
    change (-1 : ℂ) ^ r / ((r + 1 : ℕ) : ℂ) *
        elemSym 10 (fun k => starRingEnd ℂ (w k) / starRingEnd ℂ (w j)) r =
      starRingEnd ℂ ((-1 : ℂ) ^ r / ((r + 1 : ℕ) : ℂ) * elemSym 10 (fun k => w k / w j) r)
    rw [hfun, hgen 10 (fun k => w k / w j) r, map_mul, map_div₀, map_pow]
    simp
  rw [hQ] at hj
  have h11 : (11 : ℂ) * starRingEnd ℂ (dualSmaleQuotient 11 w j) =
      starRingEnd ℂ ((11 : ℂ) * dualSmaleQuotient 11 w j) := by
    rw [map_mul, map_ofNat]
  rw [h11, Complex.norm_conj] at hj
  exact hj

/-- **ORDERING C (DESCENDING)**:
    `w 0 = 1`, `1/5 < ‖w 1 - 1‖`, `0 ≤ (w 1).im`, `‖w 2‖ ≥ ‖w 3‖ ≥ ... ≥ ‖w 9‖`. -/
theorem dual_smale_11_reduce_orderingC_desc
    (houter : ∀ w : Fin 10 → ℂ,
      w 0 = 1 →
      (∀ j : Fin 10, w j ≠ 0 ∧ ‖w j‖ ≤ 1) →
      (1 / 5 : ℝ) < ‖w 1 - 1‖ →
      0 ≤ (w 1).im →
      (∀ i j : Fin 10, 2 ≤ i.val → i.val ≤ j.val → ‖w j‖ ≤ ‖w i‖) →
      ∃ j : Fin 10, 1 < ‖(11 : ℂ) * dualSmaleQuotient 11 w j‖)
    (P : ℂ[X]) (hdeg : P.natDegree = 11) (hP0 : P.eval 0 = 0) (hP'0 : (derivative P).eval 0 = 1) :
    (∃ ζ : ℂ, (derivative P).eval ζ = 0 ∧ (1 : ℝ) / 11 < ‖P.eval ζ / ζ‖) ∨
      (∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, P.eval z = (1 - (1 - c * z) ^ 11) / (11 * c)) := by
  apply dual_smale_11_reduce_to_outside_stage0
  · intro w hw0 hdisk hw1 him hasc
    set w' : Fin 10 → ℂ := fun k => w (revPerm29 k)
    have hw'0 : w' 0 = 1 := by simpa [w', revPerm29] using hw0
    have hw'1 : (1 / 5 : ℝ) < ‖w' 1 - 1‖ := by simpa [w', revPerm29] using hw1
    have hw'im : 0 ≤ (w' 1).im := by simpa [w', revPerm29] using him
    have hw'disk : ∀ j : Fin 10, w' j ≠ 0 ∧ ‖w' j‖ ≤ 1 := fun j => hdisk (revPerm29 j)
    have hw'desc : ∀ i j : Fin 10, 2 ≤ i.val → i.val ≤ j.val → ‖w' j‖ ≤ ‖w' i‖ := by
      intro i j hi hij
      have hi' : ¬ i.val < 2 := by omega
      have hj' : ¬ j.val < 2 := by omega
      simp only [w', revPerm29, Equiv.coe_fn_mk, hi', hj', ↓reduceDIte]
      exact hasc ⟨11 - j.val, by omega⟩ ⟨11 - i.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    rcases houter w' hw'0 hw'disk hw'1 hw'im hw'desc with ⟨j, hj⟩
    refine ⟨revPerm29 j, ?_⟩
    have hQ : dualSmaleQuotient 11 w' j = dualSmaleQuotient 11 w (revPerm29 j) :=
      dualSmaleQuotient_comp_equiv (n := 11) w revPerm29 j
    rwa [← hQ]
  · exact hdeg
  · exact hP0
  · exact hP'0

/-- **ORDERING B (DESCENDING)**:
    `w 0 = 1`, `0 ≤ (w 1).im`, `‖w 1‖ ≥ ‖w 2‖ ≥ ... ≥ ‖w 9‖`, `∃ j, 1/5 < ‖w j - 1‖`. -/
theorem dual_smale_11_reduce_orderingB_desc
    (houter : ∀ w : Fin 10 → ℂ,
      w 0 = 1 →
      (∀ j : Fin 10, w j ≠ 0 ∧ ‖w j‖ ≤ 1) →
      0 ≤ (w 1).im →
      (∀ i j : Fin 10, 1 ≤ i.val → i.val ≤ j.val → ‖w j‖ ≤ ‖w i‖) →
      (∃ j : Fin 10, (1 / 5 : ℝ) < ‖w j - 1‖) →
      ∃ j : Fin 10, 1 < ‖(11 : ℂ) * dualSmaleQuotient 11 w j‖)
    (P : ℂ[X]) (hdeg : P.natDegree = 11) (hP0 : P.eval 0 = 0) (hP'0 : (derivative P).eval 0 = 1) :
    (∃ ζ : ℂ, (derivative P).eval ζ = 0 ∧ (1 : ℝ) / 11 < ‖P.eval ζ / ζ‖) ∨
      (∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, P.eval z = (1 - (1 - c * z) ^ 11) / (11 * c)) := by
  apply dual_smale_11_reduce_to_modulus_sorted
  · intro w hw0 hdisk _ hasc ⟨j₀, hj₀⟩
    set w' : Fin 10 → ℂ := fun k => w (revPerm19 k)
    have hw'0 : w' 0 = 1 := by simpa [w', revPerm19] using hw0
    have hw'disk : ∀ j : Fin 10, w' j ≠ 0 ∧ ‖w' j‖ ≤ 1 := fun j => hdisk (revPerm19 j)
    have hw'desc : ∀ i j : Fin 10, 1 ≤ i.val → i.val ≤ j.val → ‖w' j‖ ≤ ‖w' i‖ := by
      intro i j hi hij
      have hi' : ¬ i.val = 0 := by omega
      have hj' : ¬ j.val = 0 := by omega
      simp only [w', revPerm19, Equiv.coe_fn_mk, hi', hj', ↓reduceDIte]
      exact hasc ⟨10 - j.val, by omega⟩ ⟨10 - i.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have hw'out : ∃ j : Fin 10, (1 / 5 : ℝ) < ‖w' j - 1‖ :=
      ⟨revPerm19.symm j₀, by simpa [w'] using hj₀⟩
    have hw'_strict : ∃ j : Fin 10, 1 < ‖(11 : ℂ) * dualSmaleQuotient 11 w' j‖ := by
      by_cases him : 0 ≤ (w' 1).im
      · exact houter w' hw'0 hw'disk him hw'desc hw'out
      · apply lift_conj_strict_11
        refine houter (fun k => starRingEnd ℂ (w' k)) (by simp [hw'0]) ?_ ?_ ?_ ?_
        · intro j
          exact ⟨(_root_.map_ne_zero (starRingEnd ℂ)).mpr (hw'disk j).1, by simpa using (hw'disk j).2⟩
        · simp only [Complex.conj_im]; linarith
        · intro i j hi hij; simp only [Complex.norm_conj]; exact hw'desc i j hi hij
        · rcases hw'out with ⟨j, hj⟩
          refine ⟨j, ?_⟩
          have hsub : starRingEnd ℂ (w' j) - 1 = starRingEnd ℂ (w' j - 1) := by simp
          rw [hsub, Complex.norm_conj]; exact hj
    rcases hw'_strict with ⟨j, hj⟩
    refine ⟨revPerm19 j, ?_⟩
    have hQ : dualSmaleQuotient 11 w' j = dualSmaleQuotient 11 w (revPerm19 j) :=
      dualSmaleQuotient_comp_equiv (n := 11) w revPerm19 j
    rwa [← hQ]
  · exact hdeg
  · exact hP0
  · exact hP'0

/-! ### Part 2: Exact `r_cut` Radial-Cut & Quadrant-Drop Theorem -/

/-- Append a single element `x` to the end of `u : Fin k → α`. -/
def snocVec {α : Type*} {k : ℕ} (u : Fin k → α) (x : α) : Fin (k + 1) → α :=
  fun i => if h : i.val < k then u ⟨i.val, h⟩ else x

/-- Lift a permutation `τ : Equiv.Perm (Fin (m + 1))` to the tail `k..k+m` of `Fin (n - 1)`,
    fixing the first `k` slots `0..k-1`. -/
private def liftTailPerm {n k m : ℕ} (hkm : k + (m + 1) = n - 1) (τ : Equiv.Perm (Fin (m + 1))) :
    Equiv.Perm (Fin (n - 1)) where
  toFun i :=
    if hi : i.val < k then i
    else ⟨k + (τ ⟨i.val - k, by omega⟩).val, by omega⟩
  invFun i :=
    if hi : i.val < k then i
    else ⟨k + (τ.symm ⟨i.val - k, by omega⟩).val, by omega⟩
  left_inv i := by
    by_cases hi : i.val < k
    · simp [hi]
    · simp only [hi, ↓reduceDIte]
      have hge : ¬ (k + (τ ⟨i.val - k, by omega⟩).val < k) := by omega
      simp only [hge, ↓reduceDIte]
      have hsub : (⟨k + (τ ⟨i.val - k, by omega⟩).val - k, by omega⟩ : Fin (m + 1)) =
          τ ⟨i.val - k, by omega⟩ := by ext; simp
      ext; dsimp only
      rw [hsub, Equiv.symm_apply_apply]
      dsimp only; omega
  right_inv i := by
    by_cases hi : i.val < k
    · simp [hi]
    · simp only [hi, ↓reduceDIte]
      have hge : ¬ (k + (τ.symm ⟨i.val - k, by omega⟩).val < k) := by omega
      simp only [hge, ↓reduceDIte]
      have hsub : (⟨k + (τ.symm ⟨i.val - k, by omega⟩).val - k, by omega⟩ : Fin (m + 1)) =
          τ.symm ⟨i.val - k, by omega⟩ := by ext; simp
      ext; dsimp only
      rw [hsub, Equiv.apply_symm_apply]
      dsimp only; omega

/-- **EXACT `r_cut` RADIAL-CUT & QUADRANT-DROP THEOREM**:
    For any `u : Fin k → ℂ`, `z : Fin (m + 1) → ℂ` with `∀ t, ‖z t‖ ≤ R`, and any `rCut`:
    EITHER `∀ t, ‖z t‖ ≤ rCut`, OR there exist a quadrant `q : Fin 4`, a dropped coordinate
    `wNext = z tMax ∈ fullQuad q rCut R`, and tail `z' : Fin m → ℂ` with `∀ t', ‖z' t'‖ ≤ ‖wNext‖`,
    such that every element of `snocVec u wNext ‖ z'` comes from `u` or `z` and any strict witness
    transfers identically to `u ‖ z`! -/
theorem radial_cut_or_drop_desc {n k m : ℕ} (hkm : k + (m + 1) = n - 1)
    {rCut R : ℝ} (u : Fin k → ℂ) (z : Fin (m + 1) → ℂ) (hz : ∀ t : Fin (m + 1), ‖z t‖ ≤ R) :
    (∀ t : Fin (m + 1), ‖z t‖ ≤ rCut) ∨
      ∃ (q : Fin 4) (tMax : Fin (m + 1)) (z' : Fin m → ℂ),
        (PolarBox.fullQuad q rCut R).mem (z tMax) ∧
        (∀ t' : Fin m, ∃ t : Fin (m + 1), z' t' = z t) ∧
        (∀ t' : Fin m, ‖z' t'‖ ≤ ‖z tMax‖) ∧
        (∀ t' : Fin m, ‖z' t'‖ ≤ R) ∧
        ((∃ t : Fin (m + 1), (1 / 5 : ℝ) < ‖z t - 1‖) →
          (1 / 5 : ℝ) < ‖z tMax - 1‖ ∨ ∃ t' : Fin m, (1 / 5 : ℝ) < ‖z' t' - 1‖) ∧
        ((∃ j : Fin (n - 1),
            1 < ‖(n : ℂ) * dualSmaleQuotient n
              (appendInvCrits (show (k + 1) + m = n - 1 by omega) (snocVec u (z tMax)) z') j‖) →
         (∃ j : Fin (n - 1),
            1 < ‖(n : ℂ) * dualSmaleQuotient n (appendInvCrits hkm u z) j‖)) := by
  by_cases hall : ∀ t : Fin (m + 1), ‖z t‖ ≤ rCut
  · exact Or.inl hall
  · right
    push Not at hall
    rcases hall with ⟨t₀, ht₀⟩
    obtain ⟨tMax, _, htMax⟩ :=
      Finset.exists_max_image (Finset.univ : Finset (Fin (m + 1))) (fun t => ‖z t‖)
        ⟨t₀, Finset.mem_univ t₀⟩
    have hlo : rCut ≤ ‖z tMax‖ := le_trans (le_of_lt ht₀) (htMax t₀ (Finset.mem_univ t₀))
    have hhi : ‖z tMax‖ ≤ R := hz tMax
    rcases PolarBox.exists_mem_fullQuad hlo hhi with ⟨q, hq⟩
    set τ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 tMax
    set z' : Fin m → ℂ := fun t => z (τ t.succ)
    have hz'_mem : ∀ t' : Fin m, ∃ t : Fin (m + 1), z' t' = z t := fun t' => ⟨τ t'.succ, rfl⟩
    have hz'_le_w : ∀ t' : Fin m, ‖z' t'‖ ≤ ‖z tMax‖ :=
      fun t' => htMax (τ t'.succ) (Finset.mem_univ _)
    have hz'_le_R : ∀ t' : Fin m, ‖z' t'‖ ≤ R :=
      fun t' => hz (τ t'.succ)
    have hout_pres : (∃ t : Fin (m + 1), (1 / 5 : ℝ) < ‖z t - 1‖) →
        (1 / 5 : ℝ) < ‖z tMax - 1‖ ∨ ∃ t' : Fin m, (1 / 5 : ℝ) < ‖z' t' - 1‖ := by
      rintro ⟨t, ht⟩
      set s : Fin (m + 1) := τ.symm t
      have hts : τ s = t := Equiv.apply_symm_apply τ t
      by_cases hs0 : s = 0
      · left
        have ht_eq : t = tMax := by
          rw [← hts, hs0]; simp [τ]
        rwa [← ht_eq]
      · right
        have hs_pos : 0 < s.val := Nat.pos_of_ne_zero (fun h => hs0 (Fin.ext h))
        refine ⟨⟨s.val - 1, by omega⟩, ?_⟩
        dsimp only [z']
        have hsucc : (⟨s.val - 1, by omega⟩ : Fin m).succ = s := by ext; simp; omega
        rw [hsucc, hts]
        exact ht
    refine ⟨q, tMax, z', hq, hz'_mem, hz'_le_w, hz'_le_R, hout_pres, ?_⟩
    rintro ⟨j, hj⟩
    set σ : Equiv.Perm (Fin (n - 1)) := liftTailPerm hkm τ
    have happ_eq :
        appendInvCrits (show (k + 1) + m = n - 1 by omega) (snocVec u (z tMax)) z' =
        fun i => appendInvCrits hkm u z (σ i) := by
      funext i
      unfold appendInvCrits finAppend snocVec
      by_cases hik : i.val < k
      · have hik1 : i.val < k + 1 := by omega
        have hσi : σ i = i := by simp [σ, liftTailPerm, hik]
        rw [hσi]
        simp [hik, hik1]
      · by_cases hi_eq : i.val = k
        · have hik1 : i.val < k + 1 := by omega
          have hσi : (σ i).val = k + tMax.val := by
            have h0 : (⟨i.val - k, by omega⟩ : Fin (m + 1)) = 0 := by ext; simp [hi_eq]
            simp [σ, liftTailPerm, hik, h0, τ]
          have hσ_ge : ¬ (σ i).val < k := by omega
          have hidx : (⟨(σ i).val - k, by omega⟩ : Fin (m + 1)) = tMax := by
            ext; simp [hσi]
          simp only [Fin.val_cast, hik1, hik, hσ_ge, ↓reduceDIte]
          exact congrArg z hidx.symm
        · have hik1 : ¬ i.val < k + 1 := by omega
          have hσi : (σ i).val = k + (τ ⟨i.val - k, by omega⟩).val := by
            simp [σ, liftTailPerm, hik]
          have hσ_ge : ¬ (σ i).val < k := by omega
          have hidx : (⟨(σ i).val - k, by omega⟩ : Fin (m + 1)) = τ ⟨i.val - k, by omega⟩ := by
            ext; simp [hσi]
          have hsucc : (⟨i.val - (k + 1), by omega⟩ : Fin m).succ = ⟨i.val - k, by omega⟩ := by
            ext; simp; omega
          simp only [Fin.val_cast, hik1, hσ_ge, ↓reduceDIte]
          dsimp only [z']
          rw [hsucc, hidx]
    refine ⟨σ j, ?_⟩
    rw [happ_eq, dualSmaleQuotient_comp_equiv (n := n) (appendInvCrits hkm u z) σ j] at hj
    exact hj

/-! ### Part 3: Compositional Proof-Tree Soundness for Degree-11 Adaptive Box Trees -/

/-- Prepend the fixed anchor `w_0 = 1` in front of `k` boxed coordinates `v : Fin k → ℂ`. -/
def prependOne {k : ℕ} (v : Fin k → ℂ) : Fin (k + 1) → ℂ :=
  fun i => if h : i.val = 0 then 1 else v ⟨i.val - 1, by omega⟩

lemma prependOne_zero {k : ℕ} (v : Fin k → ℂ) : prependOne v 0 = 1 := by
  simp [prependOne]

lemma prependOne_succ {k : ℕ} (v : Fin k → ℂ) (i : Fin k) :
    prependOne v i.succ = v i := by
  simp [prependOne]

lemma prependOne_snoc {k : ℕ} (v : Fin k → ℂ) (x : ℂ) :
    prependOne (snocVec v x) = snocVec (prependOne v) x := by
  funext i
  unfold prependOne snocVec
  by_cases h0 : i.val = 0
  · simp [h0]
  · by_cases hk : i.val - 1 < k
    · have hk1 : i.val < k + 1 := by omega
      simp [h0, hk, hk1]
    · have hk1 : ¬ i.val < k + 1 := by omega
      simp [h0, hk, hk1]

/-- Update a single box at slot `idx : Fin k`. -/
def updateBox {k : ℕ} (boxes : Fin k → PolarBox) (idx : Fin k) (B' : PolarBox) : Fin k → PolarBox :=
  fun i => if i = idx then B' else boxes i

/-- Semantic soundness predicate for a degree-11 branch-and-bound node at level `k` (`k` variable
    boxes `boxes : Fin k → PolarBox`, plus fixed `w_0 = 1`, and `m = 9 - k` remaining variables in
    the closed disk `‖z t‖ ≤ R`).
    - `ordFrom` is the first box index from which descending modulus ordering holds:
      `ordFrom = 0` for Ordering B (`‖v 0‖ ≥ ‖v 1‖ ≥ ... ≥ ‖v (k-1)‖ ≥ ‖z t‖`),
      `ordFrom = 1` for Ordering C (`‖v 1‖ ≥ ... ≥ ‖v (k-1)‖ ≥ ‖z t‖`, with `1/5 < ‖v 0 - 1‖`).
    - `requireOut` carries the Stage-0 witness:
      for Ordering B (`ordFrom = 0`), `∃ i, 1/5 < ‖v i - 1‖ ∨ ∃ t, 1/5 < ‖z t - 1‖`;
      for Ordering C (`ordFrom = 1`), `k ≥ 1 → 1/5 < ‖v 0 - 1‖`. -/
def BoxNodeClosed {k m : ℕ} (hkm : (k + 1) + m = 10)
    (boxes : Fin k → PolarBox) (R : ℝ) (ordFrom : ℕ)
    (requireOut : Bool) (requireW1Out : Bool) : Prop :=
  ∀ (v : Fin k → ℂ) (z : Fin m → ℂ),
    (∀ i : Fin k, (boxes i).mem (v i)) →
    (∀ t : Fin m, ‖z t‖ ≤ R) →
    (∀ (i j : Fin k), ordFrom ≤ i.val → i.val ≤ j.val → ‖v j‖ ≤ ‖v i‖) →
    (∀ (i : Fin k) (t : Fin m), ordFrom ≤ i.val → ‖z t‖ ≤ ‖v i‖) →
    (requireOut = true →
      (∃ i : Fin k, (1 / 5 : ℝ) < ‖v i - 1‖) ∨ (∃ t : Fin m, (1 / 5 : ℝ) < ‖z t - 1‖)) →
    (requireW1Out = true → ∀ h0 : 0 < k, (1 / 5 : ℝ) < ‖v ⟨0, h0⟩ - 1‖) →
    ∃ j : Fin 10, 1 < ‖(11 : ℂ) * dualSmaleQuotient 11 (appendInvCrits hkm (prependOne v) z) j‖

namespace BoxNodeClosed

/-- **Rule 1 (Radial Split)**: splitting box `idx` radially at `rMid`. -/
theorem of_splitR {k m : ℕ} {hkm : (k + 1) + m = 10}
    {boxes : Fin k → PolarBox} {R : ℝ} {ordFrom : ℕ} {reqOut reqW1 : Bool}
    (idx : Fin k) (rMid : ℝ)
    (hL : BoxNodeClosed hkm (updateBox boxes idx ((boxes idx).splitR rMid).1) R ordFrom reqOut reqW1)
    (hR : BoxNodeClosed hkm (updateBox boxes idx ((boxes idx).splitR rMid).2) R ordFrom reqOut reqW1) :
    BoxNodeClosed hkm boxes R ordFrom reqOut reqW1 := by
  intro v z hv hz hord htail hout hw1
  rcases PolarBox.splitR_cover rMid (hv idx) with h1 | h2
  · apply hL v z _ hz hord htail hout hw1
    intro i; unfold updateBox; split_ifs with hi
    · subst hi; exact h1
    · exact hv i
  · apply hR v z _ hz hord htail hout hw1
    intro i; unfold updateBox; split_ifs with hi
    · subst hi; exact h2
    · exact hv i

/-- **Rule 2 (Angular Split)**: splitting box `idx` angularly at `tMid`. -/
theorem of_splitT {k m : ℕ} {hkm : (k + 1) + m = 10}
    {boxes : Fin k → PolarBox} {R : ℝ} {ordFrom : ℕ} {reqOut reqW1 : Bool}
    (idx : Fin k) (tMid : ℝ)
    (hL : BoxNodeClosed hkm (updateBox boxes idx ((boxes idx).splitT tMid).1) R ordFrom reqOut reqW1)
    (hR : BoxNodeClosed hkm (updateBox boxes idx ((boxes idx).splitT tMid).2) R ordFrom reqOut reqW1) :
    BoxNodeClosed hkm boxes R ordFrom reqOut reqW1 := by
  intro v z hv hz hord htail hout hw1
  rcases PolarBox.splitT_cover tMid (hv idx) with h1 | h2
  · apply hL v z _ hz hord htail hout hw1
    intro i; unfold updateBox; split_ifs with hi
    · subst hi; exact h1
    · exact hv i
  · apply hR v z _ hz hord htail hout hw1
    intro i; unfold updateBox; split_ifs with hi
    · subst hi; exact h2
    · exact hv i

/-- **Rule 3 (Empty Ordering Prune)**: `ordFrom ≤ i ≤ j` and `(boxes i).rHi < (boxes j).rLo`. -/
theorem of_empty_order {k m : ℕ} {hkm : (k + 1) + m = 10}
    {boxes : Fin k → PolarBox} {R : ℝ} {ordFrom : ℕ} {reqOut reqW1 : Bool}
    {i j : Fin k} (hi_val : (boxes i).Valid) (hj_val : (boxes j).Valid)
    (hord_idx : ordFrom ≤ i.val) (hij : i.val ≤ j.val)
    (hempty : (boxes i).rHi < (boxes j).rLo) :
    BoxNodeClosed hkm boxes R ordFrom reqOut reqW1 := by
  intro v _ hv _ hord _ _ _
  have h1 := (PolarBox.mem_norm_bounds hi_val (hv i)).2
  have h2 := (PolarBox.mem_norm_bounds hj_val (hv j)).1
  have h3 := hord i j hord_idx hij
  linarith

/-- **Rule 4 (Upper Radius Clipping)**: `ordFrom ≤ i ≤ j` clips `(boxes j).rHi` to `min (boxes j).rHi (boxes i).rHi`. -/
theorem of_clip_rHi {k m : ℕ} {hkm : (k + 1) + m = 10}
    {boxes : Fin k → PolarBox} {R : ℝ} {ordFrom : ℕ} {reqOut reqW1 : Bool}
    {i j : Fin k} (hi_val : (boxes i).Valid) (hj_val : (boxes j).Valid)
    (hord_idx : ordFrom ≤ i.val) (hij : i.val ≤ j.val)
    (hclosed : BoxNodeClosed hkm
      (updateBox boxes j ⟨(boxes j).q, (boxes j).rLo, min (boxes j).rHi (boxes i).rHi,
        (boxes j).tLo, (boxes j).tHi⟩) R ordFrom reqOut reqW1) :
    BoxNodeClosed hkm boxes R ordFrom reqOut reqW1 := by
  intro v z hv hz hord htail hout hw1
  apply hclosed v z _ hz hord htail hout hw1
  intro l; unfold updateBox; split_ifs with hl
  · subst hl
    rcases hv l with ⟨r, t, hrlo, hrhi, htlo, hthi, hvl⟩
    have hnorm_i := (PolarBox.mem_norm_bounds hi_val (hv i)).2
    have hnorm_l : ‖v l‖ ≤ ‖v i‖ := hord i l hord_idx hij
    have hr0 : 0 ≤ r := le_trans hj_val.1 hrlo
    have hrl_eq : ‖v l‖ = r := by
      rw [hvl, norm_mul, norm_mul, norm_rotQ, norm_stereoUnit, mul_one, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hr0]
    exact ⟨r, t, hrlo, le_min hrhi (by linarith), htlo, hthi, hvl⟩
  · exact hv l

/-- **Rule 5 (Tighten Tail Disk Radius `R`)**: if `ordFrom ≤ i`, tighten `R` to `min R (boxes i).rHi`
    (exact counterpart of `let r_max = b_last.r_hi as f64 / S_F;`). -/
theorem of_tighten_R {k m : ℕ} {hkm : (k + 1) + m = 10}
    {boxes : Fin k → PolarBox} {R : ℝ} {ordFrom : ℕ} {reqOut reqW1 : Bool}
    {i : Fin k} (hi_val : (boxes i).Valid) (hord_idx : ordFrom ≤ i.val)
    (hclosed : BoxNodeClosed hkm boxes (min R (boxes i).rHi) ordFrom reqOut reqW1) :
    BoxNodeClosed hkm boxes R ordFrom reqOut reqW1 := by
  intro v z hv hz hord htail hout hw1
  apply hclosed v z hv _ hord htail hout hw1
  intro t
  have h1 : ‖z t‖ ≤ ‖v i‖ := htail i t hord_idx
  have h2 : ‖v i‖ ≤ (boxes i).rHi := (PolarBox.mem_norm_bounds hi_val (hv i)).2
  exact le_min (hz t) (le_trans h1 h2)

/-- Prepend a single element `x` at slot `0` of a `Fin k → α` vector. -/
def consVec {α : Type*} {k : ℕ} (x : α) (v : Fin k → α) : Fin (k + 1) → α :=
  fun i => if h : i.val = 0 then x else v ⟨i.val - 1, by omega⟩

private def rotFwd {k : ℕ} (hk : k + 1 < 10) (i : Fin 10) : Fin 10 :=
  if i.val = 1 then ⟨k + 1, hk⟩
  else if h : 2 ≤ i.val ∧ i.val ≤ k + 1 then ⟨i.val - 1, by omega⟩
  else i

private def rotInv {k : ℕ} (hk : k + 1 < 10) (j : Fin 10) : Fin 10 :=
  if j.val = k + 1 then ⟨1, by omega⟩
  else if h : 1 ≤ j.val ∧ j.val ≤ k then ⟨j.val + 1, by omega⟩
  else j

/-- Rotate slot `k + 1` down to slot `1` inside `Fin 10`, shifting `1..k` up to `2..k+1`
    and fixing `0` and `k+2..9`. -/
private def rotateToSlot1Perm {k : ℕ} (hk : k + 1 < 10) : Equiv.Perm (Fin 10) where
  toFun := rotFwd hk
  invFun := rotInv hk
  left_inv i := by
    by_cases h1 : i.val = 1
    · have hy : rotFwd hk i = ⟨k + 1, hk⟩ := by unfold rotFwd; rw [if_pos h1]
      rw [hy]; ext; unfold rotInv; dsimp only; rw [if_pos rfl]; dsimp; omega
    · by_cases h2 : 2 ≤ i.val ∧ i.val ≤ k + 1
      · have hy : rotFwd hk i = ⟨i.val - 1, by omega⟩ := by unfold rotFwd; rw [if_neg h1, dif_pos h2]
        have hne : i.val - 1 ≠ k + 1 := by omega
        have hrg : 1 ≤ i.val - 1 ∧ i.val - 1 ≤ k := by omega
        rw [hy]; ext; unfold rotInv; dsimp only; rw [if_neg hne, dif_pos hrg]; dsimp; omega
      · have hy : rotFwd hk i = i := by unfold rotFwd; rw [if_neg h1, dif_neg h2]
        have hne : i.val ≠ k + 1 := by omega
        have hrg : ¬ (1 ≤ i.val ∧ i.val ≤ k) := by omega
        rw [hy]; ext; unfold rotInv; rw [if_neg hne, dif_neg hrg]
  right_inv j := by
    by_cases hk1 : j.val = k + 1
    · have hy : rotInv hk j = ⟨1, by omega⟩ := by unfold rotInv; rw [if_pos hk1]
      rw [hy]; ext; unfold rotFwd; dsimp only; rw [if_pos rfl]; dsimp; omega
    · by_cases hrg : 1 ≤ j.val ∧ j.val ≤ k
      · have hy : rotInv hk j = ⟨j.val + 1, by omega⟩ := by unfold rotInv; rw [if_neg hk1, dif_pos hrg]
        have hne1 : j.val + 1 ≠ 1 := by omega
        have hrg2 : 2 ≤ j.val + 1 ∧ j.val + 1 ≤ k + 1 := by omega
        rw [hy]; ext; unfold rotFwd; dsimp only; rw [if_neg hne1, dif_pos hrg2]; dsimp
      · have hy : rotInv hk j = j := by unfold rotInv; rw [if_neg hk1, dif_neg hrg]
        have hne1 : j.val ≠ 1 := by omega
        have hrg2 : ¬ (2 ≤ j.val ∧ j.val ≤ k + 1) := by omega
        rw [hy]; ext; unfold rotFwd; rw [if_neg hne1, dif_neg hrg2]

/-- **Rule 6 (Ordering C Stage-0 Prune)**: when `requireW1Out = true` and `B₀` lies inside `D(1, 1/5)`. -/
theorem of_stage0_w1_prune {k m : ℕ} {hkm : (k + 1) + m = 10}
    {boxes : Fin k → PolarBox} {R : ℝ} {ordFrom : ℕ} {reqOut : Bool}
    (hk0 : 0 < k) (hB0 : (boxes ⟨0, hk0⟩).Valid)
    (hinside : ‖(boxes ⟨0, hk0⟩).center - 1‖ + (boxes ⟨0, hk0⟩).radius ≤ 1 / 5) :
    BoxNodeClosed hkm boxes R ordFrom reqOut true := by
  intro v _ hv _ _ _ _ hw1
  have hle := (PolarBox.mem_dist_to_one_bounds hB0 (hv ⟨0, hk0⟩)).2
  have hgt := hw1 rfl hk0
  linarith

/-- **Rule 6b (Ordering B Stage-0 Corner Witness Extraction)**:
    When `requireOut = true` and EVERY currently boxed variable `B₀, ..., B_{k-1}` lies inside
    the Stage-0 ball `D(1, 1/5)`, the outside-ball witness `1/5 < ‖w - 1‖` MUST lie in the tail `z`.
    Extracting that witness into slot `0` (covered by the 4 quadrants `fullQuad q 0 R`) upgrades
    the node directly to `requireW1Out = true` (so sub-boxes of slot `0` inside `D(1, 1/5)` are
    immediately pruned by `of_stage0_w1_prune`) while preserving descending-modulus ordering from
    `ordFrom + 1` onward! Closes Ordering B's single `(1, 1)` extremal corner (`tid = 776`). -/
theorem of_stage0_extract_to_orderingC {k m : ℕ} {hkm : (k + 1) + (m + 1) = 10}
    {boxes : Fin k → PolarBox} {R : ℝ} {ordFrom : ℕ} {reqW1 : Bool}
    (hval : ∀ i : Fin k, (boxes i).Valid)
    (hall_in : ∀ i : Fin k, ‖(boxes i).center - 1‖ + (boxes i).radius ≤ 1 / 5)
    (hquads : ∀ q : Fin 4,
      BoxNodeClosed (show ((k + 1) + 1) + m = 10 by omega)
        (consVec (PolarBox.fullQuad q 0 R) boxes) R (ordFrom + 1) false true) :
    BoxNodeClosed hkm boxes R ordFrom true reqW1 := by
  intro v z hv hz hord htail hout _
  have hz_out : ∃ t₀ : Fin (m + 1), (1 / 5 : ℝ) < ‖z t₀ - 1‖ := by
    rcases hout rfl with ⟨i, hi⟩ | ht
    · have hle := (PolarBox.mem_dist_to_one_bounds (hval i) (hv i)).2
      linarith [hall_in i]
    · exact ht
  rcases hz_out with ⟨t₀, ht₀⟩
  rcases PolarBox.exists_mem_fullQuad (norm_nonneg (z t₀)) (hz t₀) with ⟨q, hq⟩
  set τ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 t₀
  set z' : Fin m → ℂ := fun t => z (τ t.succ)
  set v' : Fin (k + 1) → ℂ := consVec (z t₀) v
  have hsub : ∃ j : Fin 10,
      1 < ‖(11 : ℂ) * dualSmaleQuotient 11
        (appendInvCrits (n := 11) (show ((k + 1) + 1) + m = 10 by omega) (prependOne v') z') j‖ := by
    apply hquads q v' z'
    · intro i
      unfold v' consVec
      by_cases hi0 : i.val = 0
      · simp only [hi0, ↓reduceDIte]; exact hq
      · simp only [hi0, ↓reduceDIte]; exact hv ⟨i.val - 1, by omega⟩
    · intro t'; exact hz (τ t'.succ)
    · intro i j hi hij
      have hi0 : i.val ≠ 0 := by omega
      have hj0 : j.val ≠ 0 := by omega
      unfold v' consVec
      simp only [hi0, hj0, ↓reduceDIte]
      exact hord ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    · intro i t' hi
      have hi0 : i.val ≠ 0 := by omega
      unfold v' consVec
      simp only [hi0, ↓reduceDIte]
      exact htail ⟨i.val - 1, by omega⟩ (τ t'.succ) (by dsimp; omega)
    · intro hf; exact absurd hf (by decide)
    · intro _ h0
      simpa [v', consVec] using ht₀
  set σ₁ : Equiv.Perm (Fin 10) := liftTailPerm (n := 11) hkm τ
  set σ₂ : Equiv.Perm (Fin 10) := rotateToSlot1Perm (show k + 1 < 10 by omega)
  set σ : Equiv.Perm (Fin 10) := σ₂.trans σ₁
  have happ_eq :
      appendInvCrits (n := 11) (show ((k + 1) + 1) + m = 10 by omega) (prependOne v') z' =
      fun i => appendInvCrits (n := 11) hkm (prependOne v) z (σ i) := by
    funext i
    unfold appendInvCrits finAppend prependOne v' consVec
    by_cases hi0 : i.val = 0
    · have hσ2 : σ₂ i = i := by
        have h1 : i.val ≠ 1 := by omega
        have h2 : ¬ (2 ≤ i.val ∧ i.val ≤ k + 1) := by omega
        dsimp only [σ₂, rotateToSlot1Perm, Equiv.coe_fn_mk, rotFwd]
        rw [if_neg h1, dif_neg h2]
      have hσ : σ i = i := by
        rw [Equiv.trans_apply, hσ2]
        dsimp only [σ₁, liftTailPerm, Equiv.coe_fn_mk]
        rw [dif_pos (by omega)]
      rw [hσ]
      simp [hi0]
    · by_cases hi1 : i.val = 1
      · have hσ2 : σ₂ i = ⟨k + 1, by omega⟩ := by
          dsimp only [σ₂, rotateToSlot1Perm, Equiv.coe_fn_mk, rotFwd]
          rw [if_pos hi1]
        have hσ : (σ i).val = (k + 1) + t₀.val := by
          rw [Equiv.trans_apply, hσ2]
          dsimp only [σ₁, liftTailPerm, Equiv.coe_fn_mk]
          rw [dif_neg (by omega)]
          dsimp only
          have h0 : (⟨k + 1 - (k + 1), by omega⟩ : Fin (m + 1)) = 0 := by ext; simp
          rw [h0]
          simp [τ]
        have hk2 : i.val < k + 1 + 1 := by omega
        have hσ_ge : ¬ (σ i).val < k + 1 := by omega
        have hidx : (⟨(σ i).val - (k + 1), by omega⟩ : Fin (m + 1)) = t₀ := by ext; simp [hσ]
        have hi1_sub : i.val - 1 = 0 := by omega
        simp only [Fin.val_cast, hk2, hi0, hi1_sub, hσ_ge, ↓reduceDIte]
        exact congrArg z hidx.symm
      · by_cases hik : i.val < k + 1 + 1
        · have hrg : 2 ≤ i.val ∧ i.val ≤ k + 1 := by omega
          have hσ2 : σ₂ i = ⟨i.val - 1, by omega⟩ := by
            dsimp only [σ₂, rotateToSlot1Perm, Equiv.coe_fn_mk, rotFwd]
            rw [if_neg hi1, dif_pos hrg]
          have hσ : σ i = ⟨i.val - 1, by omega⟩ := by
            rw [Equiv.trans_apply, hσ2]
            dsimp only [σ₁, liftTailPerm, Equiv.coe_fn_mk]
            rw [dif_pos (by dsimp; omega)]
          have hσ_val : (σ i).val = i.val - 1 := by rw [hσ]
          have hσ_lt : (σ i).val < k + 1 := by omega
          have hσ_ne0 : (σ i).val ≠ 0 := by omega
          have hi1_ne0 : i.val - 1 ≠ 0 := by omega
          simp only [Fin.val_cast, hik, hi0, hi1_ne0, hσ_lt, hσ_ne0, ↓reduceDIte]
          congr 1; ext; dsimp; omega
        · have hrg : ¬ (2 ≤ i.val ∧ i.val ≤ k + 1) := by omega
          have hσ2 : σ₂ i = i := by
            dsimp only [σ₂, rotateToSlot1Perm, Equiv.coe_fn_mk, rotFwd]
            rw [if_neg hi1, dif_neg hrg]
          have hσ : (σ i).val = (k + 1) + (τ ⟨i.val - (k + 1), by omega⟩).val := by
            rw [Equiv.trans_apply, hσ2]
            dsimp only [σ₁, liftTailPerm, Equiv.coe_fn_mk]
            rw [dif_neg (by omega)]
          have hσ_ge : ¬ (σ i).val < k + 1 := by omega
          have hidx : (⟨(σ i).val - (k + 1), by omega⟩ : Fin (m + 1)) = τ ⟨i.val - (k + 1), by omega⟩ := by
            ext; simp [hσ]
          have hsucc : (⟨i.val - (k + 1 + 1), by omega⟩ : Fin m).succ = ⟨i.val - (k + 1), by omega⟩ := by
            ext; simp; omega
          simp only [Fin.val_cast, hik, hσ_ge, ↓reduceDIte]
          dsimp only [z']
          rw [hsucc, hidx]
  rcases hsub with ⟨j, hj⟩
  refine ⟨σ j, ?_⟩
  rw [happ_eq, dualSmaleQuotient_comp_equiv (n := 11)
    (appendInvCrits (n := 11) hkm (prependOne v) z) σ j] at hj
  exact hj

/-- **Rule 7 (Adaptive `r_cut` + 4-Quadrant Drop)**:
    Closes the `r_cut` branch at level `k`, and drops the complement `rCut ≤ ‖z tMax‖ ≤ R`
    into all 4 quadrants `q : Fin 4` at level `k + 1`, AUTOMATICALLY preserving ALL descending
    modulus invariants (`hord`, `htail`) and Stage-0 witnesses (`reqOut`, `reqW1`)! -/
theorem of_rcut_drop {k m : ℕ} {hkm : (k + 1) + (m + 1) = 10}
    {boxes : Fin k → PolarBox} {R : ℝ} {ordFrom : ℕ} {reqOut reqW1 : Bool}
    (hreqW1_k : reqW1 = true → 0 < k) (rCut : ℝ)
    (hcut : BoxNodeClosed hkm boxes rCut ordFrom reqOut reqW1)
    (hquads : ∀ q : Fin 4,
      BoxNodeClosed (show ((k + 1) + 1) + m = 10 by omega)
        (snocVec boxes (PolarBox.fullQuad q rCut R)) R ordFrom reqOut reqW1) :
    BoxNodeClosed hkm boxes R ordFrom reqOut reqW1 := by
  intro v z hv hz hord htail hout hw1
  rcases radial_cut_or_drop_desc (n := 11) (k := k + 1) (m := m) hkm (rCut := rCut) (R := R)
    (prependOne v) z hz with hle | ⟨q, tMax, z', hq, hz'_mem, hz'_le_w, hz'_le_R, hout_pres, hlift⟩
  · exact hcut v z hv hle hord htail hout hw1
  · apply hlift
    rw [← prependOne_snoc]
    apply hquads q (snocVec v (z tMax)) z'
    · intro i; unfold snocVec; split_ifs with hi
      · exact hv ⟨i.val, hi⟩
      · exact hq
    · exact hz'_le_R
    · intro i j hi hij
      unfold snocVec
      by_cases hj : j.val < k
      · have hik : i.val < k := by omega
        simp only [hik, hj, ↓reduceDIte]
        exact hord ⟨i.val, hik⟩ ⟨j.val, hj⟩ hi hij
      · by_cases hik : i.val < k
        · simp only [hik, hj, ↓reduceDIte]
          exact htail ⟨i.val, hik⟩ tMax hi
        · simp only [hik, hj, ↓reduceDIte]
          exact le_rfl
    · intro i t' hi
      unfold snocVec
      by_cases hik : i.val < k
      · simp only [hik, ↓reduceDIte]
        rcases hz'_mem t' with ⟨t, ht⟩
        rw [ht]
        exact htail ⟨i.val, hik⟩ t hi
      · simp only [hik, ↓reduceDIte]
        exact hz'_le_w t'
    · intro hreq
      rcases hout hreq with ⟨i, hi⟩ | hz_out
      · left; refine ⟨⟨i.val, by omega⟩, ?_⟩; simp only [snocVec, i.isLt, ↓reduceDIte]; exact hi
      · rcases hout_pres hz_out with hmax_out | ⟨t', ht'⟩
        · left; refine ⟨⟨k, by omega⟩, ?_⟩; simp only [snocVec, lt_irrefl, ↓reduceDIte]; exact hmax_out
        · right; exact ⟨t', ht'⟩
    · intro hreq _
      have hk0 : 0 < k := hreqW1_k hreq
      simp only [snocVec, hk0, ↓reduceDIte]
      exact hw1 hreq hk0

/-- **Rule 8 (GWS Pointwise / Center-to-Box Homotopy + Schur-Cohn Leaf)**:
    Direct pure-kernel bridge to `kvar_gws_combo_of_center_and_perturbation` centered at
    `u_c = prependOne (fun i => (boxes i).center)` (exact match with `gws_pointwise.rs`!). -/
theorem of_gws_combo {k m : ℕ} {hkm : (k + 1) + m = 10}
    {boxes : Fin k → PolarBox} {R c ε : ℝ} {ordFrom : ℕ} {reqOut reqW1 : Bool}
    (hm : 1 ≤ m) (hR : 0 < R) (hε : 0 ≤ ε) (hmargin : 1 + ε < c)
    (α : Fin (k + 1) → ℂ) (hα : ∑ i : Fin (k + 1), ‖α i‖ ≤ 1)
    (hschur : schurCohnOk (kvarComboPolyVec 11 (k + 1) m R (prependOne (fun i => (boxes i).center)) α))
    (hcenter_bdy : ∀ ζ : ℂ, ‖ζ‖ = 1 →
      c ≤ ‖evalCoeffVec (kvarComboPolyVec 11 (k + 1) m R (prependOne (fun i => (boxes i).center)) α) ζ‖)
    (hpert_bdy : ∀ (v : Fin k → ℂ) (ζ : ℂ), (∀ i : Fin k, (boxes i).mem (v i)) → ‖ζ‖ = 1 →
      ‖evalCoeffVec (kvarComboPolyVec 11 (k + 1) m R (prependOne v) α) ζ -
        evalCoeffVec (kvarComboPolyVec 11 (k + 1) m R (prependOne (fun i => (boxes i).center)) α) ζ‖ ≤ ε) :
    BoxNodeClosed hkm boxes R ordFrom reqOut reqW1 := by
  intro v z hv hz _ _ _ _
  exact kvar_gws_combo_of_center_and_perturbation (n := 11) (by omega) hkm hm hR hε hmargin
    (prependOne (fun i => (boxes i).center)) (prependOne v) z hz α hα
    hschur hcenter_bdy (fun ζ hζ => hpert_bdy v ζ hv hζ)

/-- **Rule 9 (Exterior Laguerre Polar + Gauss-Lucas Schur-Cohn-Fujiwara SOS Leaf)**:
    Direct pure-kernel bridge to `kvar_polar_schur_sos_box_exceeds_one` (subsumes BOTH
    `SchurSosTemplate` when `P_cnt = 0` AND `PolarSchurSosTemplate` for arbitrary `poles` with `1 ≤ ‖poles p‖`). -/
theorem of_polar_schur_sos {k m P_cnt L : ℕ} {hkm : (k + 1) + m = 10}
    {boxes : Fin k → PolarBox} {R c : ℝ} {ordFrom : ℕ} {reqOut reqW1 : Bool}
    (hR : 0 < R) (hc : 1 < c)
    (lam : Fin (k + 1) → ℝ) (hlam_nn : ∀ i : Fin (k + 1), 0 ≤ lam i)
    (hlam_sum : ∑ i : Fin (k + 1), lam i = 1)
    (M_box : (Fin (m + 1) → ℂ) → ℝ)
    (hbox_le : ∀ (v : Fin k → ℂ) (a : Fin (m + 1) → ℂ), (∀ i : Fin k, (boxes i).mem (v i)) →
      M_box a ≤ ∑ i : Fin (k + 1), lam i *
        ‖∑ r : Fin (m + 1), kvarAffineRow 11 (k + 1) m R (prependOne v) i r * a r‖ ^ 2)
    (S : Fin m → ℕ)
    (w : (d : Fin m) → Fin (S d) → ℝ) (hw_nn : ∀ (d : Fin m) (s : Fin (S d)), 0 ≤ w d s)
    (v_vec : (d : Fin m) → Fin (S d) → Fin (m - d.val) → ℂ)
    (poles : Fin P_cnt → ℂ) (hpoles : ∀ p : Fin P_cnt, 1 ≤ ‖poles p‖)
    (Sp : Fin P_cnt → Fin m → ℕ)
    (wp : (p : Fin P_cnt) → (d : Fin m) → Fin (Sp p d) → ℝ)
    (hwp_nn : ∀ (p : Fin P_cnt) (d : Fin m) (s : Fin (Sp p d)), 0 ≤ wp p d s)
    (vp : (p : Fin P_cnt) → (d : Fin m) → Fin (Sp p d) → Fin (m - d.val) → ℂ)
    (F : Fin L → (Fin (m + 1) → ℂ) → ℂ)
    (hsos_box : ∀ a : Fin (m + 1) → ℂ,
      M_box a - c * ‖a 0‖ ^ 2
        - (∑ d : Fin m, ∑ s : Fin (S d), w d s * schurFujiwaraForm (derivCoeff m d.val a) (v_vec d s))
        - (∑ p : Fin P_cnt, ∑ d : Fin m, ∑ s : Fin (Sp p d),
            wp p d s * schurFujiwaraForm (polarDerivIterCoeff m d.val (le_of_lt d.isLt) (poles p) a) (vp p d s))
      = ∑ q : Fin L, ‖F q a‖ ^ 2) :
    BoxNodeClosed hkm boxes R ordFrom reqOut reqW1 := by
  intro v z hv hz _ _ _ _
  exact kvar_polar_schur_sos_box_exceeds_one (n := 11) (by omega) hkm hR hc
    (prependOne v) z hz lam hlam_nn hlam_sum M_box (fun a => hbox_le v a hv)
    S w hw_nn v_vec poles hpoles Sp wp hwp_nn vp F hsos_box

end BoxNodeClosed

/-! ### Part 4: Master End-to-End Literal-Polynomial Assembly Theorems (Degree 11) -/

/-- Helper to split a `Fin 10 → ℂ` with `w 0 = 1` into `v : Fin 1 → ℂ` and `z : Fin 8 → ℂ`. -/
private lemma eq_append_1_8 (w : Fin 10 → ℂ) (hw0 : w 0 = 1) :
    w = appendInvCrits (n := 11) (show (1 + 1) + 8 = 10 by omega)
          (prependOne (fun _ : Fin 1 => w 1)) (fun t : Fin 8 => w ⟨t.val + 2, by omega⟩) := by
  funext i
  unfold appendInvCrits finAppend prependOne
  by_cases h0 : i.val = 0
  · have hi : i = 0 := Fin.ext h0
    subst hi; simpa [Fin.val_cast] using hw0
  · by_cases h2 : i.val < 2
    · have hi : i = 1 := Fin.ext (by omega)
      subst hi; simp
    · simp only [Fin.val_cast, h2, ↓reduceDIte]
      congr 1; ext; dsimp; omega

/-- Helper to split a `Fin 10 → ℂ` with `w 0 = 1` into `v : Fin 0 → ℂ` and `z : Fin 9 → ℂ`. -/
private lemma eq_append_0_9 (w : Fin 10 → ℂ) (hw0 : w 0 = 1) :
    w = appendInvCrits (n := 11) (show (0 + 1) + 9 = 10 by omega)
          (prependOne (Fin.elim0 : Fin 0 → ℂ)) (fun t : Fin 9 => w ⟨t.val + 1, by omega⟩) := by
  funext i
  unfold appendInvCrits finAppend prependOne
  by_cases h0 : i.val = 0
  · have hi : i = 0 := Fin.ext h0
    subst hi; simpa [Fin.val_cast] using hw0
  · have h1 : ¬ i.val < 1 := by omega
    simp only [Fin.val_cast, h1, ↓reduceDIte]
    congr 1; ext; dsimp; omega

/-- **END-TO-END DEGREE-11 MASTER ASSEMBLY THEOREM (ORDERING C)**:
    If the two upper-half unit-disk quadrants `fullQuad 0 0 1` and `fullQuad 1 0 1` for `w_1`
    are closed under `BoxNodeClosed` (with `ordFrom = 1`, `requireW1Out = true` so every box
    inside `D(1, 1/5)` is pruned in zero steps!), then the **Degree 11 Dual Smale Mean Value
    Conjecture** holds with strict extremal uniqueness for EVERY literal degree-11 polynomial
    `P : ℂ[X]` (`P(0) = 0, P'(0) = 1`)! -/
theorem dual_smale_11_of_orderingC_polarCover
    (hQ0 : BoxNodeClosed (show (1 + 1) + 8 = 10 by omega)
      (fun _ : Fin 1 => PolarBox.fullQuad 0 0 1) 1 1 false true)
    (hQ1 : BoxNodeClosed (show (1 + 1) + 8 = 10 by omega)
      (fun _ : Fin 1 => PolarBox.fullQuad 1 0 1) 1 1 false true)
    (P : ℂ[X]) (hdeg : P.natDegree = 11) (hP0 : P.eval 0 = 0) (hP'0 : (derivative P).eval 0 = 1) :
    (∃ ζ : ℂ, (derivative P).eval ζ = 0 ∧ (1 : ℝ) / 11 < ‖P.eval ζ / ζ‖) ∨
      (∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, P.eval z = (1 - (1 - c * z) ^ 11) / (11 * c)) := by
  apply dual_smale_11_reduce_orderingC_desc _ P hdeg hP0 hP'0
  intro w hw0 hdisk hw1 him hdesc
  set v : Fin 1 → ℂ := fun _ => w 1
  set z : Fin 8 → ℂ := fun t => w ⟨t.val + 2, by omega⟩
  have hz : ∀ t : Fin 8, ‖z t‖ ≤ 1 := fun t => (hdisk ⟨t.val + 2, by omega⟩).2
  have hord : ∀ (i j : Fin 1), 1 ≤ i.val → i.val ≤ j.val → ‖v j‖ ≤ ‖v i‖ := by
    intro i _ hi; omega
  have htail : ∀ (i : Fin 1) (t : Fin 8), 1 ≤ i.val → ‖z t‖ ≤ ‖v i‖ := by
    intro i _ hi; omega
  have hw1_req : true = true → ∀ h0 : 0 < 1, (1 / 5 : ℝ) < ‖v ⟨0, h0⟩ - 1‖ :=
    fun _ _ => hw1
  rw [eq_append_1_8 w hw0]
  rcases PolarBox.exists_mem_upperHalfQuad (norm_nonneg (w 1)) (hdisk 1).2 him with hmem0 | hmem1
  · exact hQ0 v z (fun _ => hmem0) hz hord htail (fun hf => absurd hf (by decide)) hw1_req
  · exact hQ1 v z (fun _ => hmem1) hz hord htail (fun hf => absurd hf (by decide)) hw1_req

/-- **END-TO-END DEGREE-11 MASTER ASSEMBLY THEOREM (ORDERING B)**:
    If Stage 1b closes the 0-var ball `‖z t‖ ≤ R1b` (`0 ≤ R1b ≤ 1`) AND the two upper-half
    annulus quadrants `fullQuad 0 R1b 1` and `fullQuad 1 R1b 1` close at level `k = 1` with
    descending modulus ordering (`ordFrom = 0`) and Stage-0 witness (`requireOut = true`), then
    the **Degree 11 Dual Smale Mean Value Conjecture** holds with strict extremal uniqueness
    for EVERY literal degree-11 polynomial `P : ℂ[X]` (`P(0) = 0, P'(0) = 1`)! -/
theorem dual_smale_11_of_orderingB_polarCover {R1b : ℝ}
    (hStage1b : BoxNodeClosed (show (0 + 1) + 9 = 10 by omega)
      (Fin.elim0 : Fin 0 → PolarBox) R1b 0 true false)
    (hQ0 : BoxNodeClosed (show (1 + 1) + 8 = 10 by omega)
      (fun _ : Fin 1 => PolarBox.fullQuad 0 R1b 1) 1 0 true false)
    (hQ1 : BoxNodeClosed (show (1 + 1) + 8 = 10 by omega)
      (fun _ : Fin 1 => PolarBox.fullQuad 1 R1b 1) 1 0 true false)
    (P : ℂ[X]) (hdeg : P.natDegree = 11) (hP0 : P.eval 0 = 0) (hP'0 : (derivative P).eval 0 = 1) :
    (∃ ζ : ℂ, (derivative P).eval ζ = 0 ∧ (1 : ℝ) / 11 < ‖P.eval ζ / ζ‖) ∨
      (∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, P.eval z = (1 - (1 - c * z) ^ 11) / (11 * c)) := by
  apply dual_smale_11_reduce_orderingB_desc _ P hdeg hP0 hP'0
  intro w hw0 hdisk him hdesc ⟨j₀, hj₀⟩
  have hj₀_ne0 : j₀ ≠ 0 := by intro h0; subst h0; rw [hw0, sub_self, norm_zero] at hj₀; linarith
  by_cases hle : ‖w 1‖ ≤ R1b
  · -- All `w 1..w 9` have `‖w j‖ ≤ ‖w 1‖ ≤ R1b` → closed by Stage 1b!
    set z : Fin 9 → ℂ := fun t => w ⟨t.val + 1, by omega⟩
    have hz : ∀ t : Fin 9, ‖z t‖ ≤ R1b := fun t =>
      le_trans (hdesc 1 ⟨t.val + 1, by omega⟩ (by decide) (by dsimp; omega)) hle
    have hout : true = true →
        (∃ i : Fin 0, (1 / 5 : ℝ) < ‖(Fin.elim0 : Fin 0 → ℂ) i - 1‖) ∨
        (∃ t : Fin 9, (1 / 5 : ℝ) < ‖z t - 1‖) := by
      intro _; right
      have hj_pos : 0 < j₀.val := Nat.pos_of_ne_zero (fun h => hj₀_ne0 (Fin.ext h))
      refine ⟨⟨j₀.val - 1, by omega⟩, ?_⟩
      dsimp only [z]
      have heq : (⟨j₀.val - 1 + 1, by omega⟩ : Fin 10) = j₀ := by ext; simp; omega
      rw [heq]; exact hj₀
    rw [eq_append_0_9 w hw0]
    exact hStage1b Fin.elim0 z (fun i => Fin.elim0 i) hz (fun i => Fin.elim0 i)
      (fun i => Fin.elim0 i) hout (fun hf => absurd hf (by decide))
  · -- `R1b < ‖w 1‖ ≤ 1`, `0 ≤ (w 1).im` → covered by `fullQuad 0 R1b 1` or `fullQuad 1 R1b 1`!
    push Not at hle
    set v : Fin 1 → ℂ := fun _ => w 1
    set z : Fin 8 → ℂ := fun t => w ⟨t.val + 2, by omega⟩
    have hz : ∀ t : Fin 8, ‖z t‖ ≤ 1 := fun t => (hdisk ⟨t.val + 2, by omega⟩).2
    have hord : ∀ (i j : Fin 1), 0 ≤ i.val → i.val ≤ j.val → ‖v j‖ ≤ ‖v i‖ := by
      intro i j _ _; simp [v]
    have htail : ∀ (i : Fin 1) (t : Fin 8), 0 ≤ i.val → ‖z t‖ ≤ ‖v i‖ := by
      intro i t _; dsimp only [v, z]
      exact hdesc 1 ⟨t.val + 2, by omega⟩ (by decide) (by dsimp; omega)
    have hout : true = true →
        (∃ i : Fin 1, (1 / 5 : ℝ) < ‖v i - 1‖) ∨ (∃ t : Fin 8, (1 / 5 : ℝ) < ‖z t - 1‖) := by
      intro _
      by_cases hj1 : j₀.val = 1
      · left; refine ⟨0, ?_⟩; dsimp only [v]; rwa [show (1 : Fin 10) = j₀ from Fin.ext hj1.symm]
      · right
        have hj_ge2 : 2 ≤ j₀.val := by
          have : j₀.val ≠ 0 := fun h => hj₀_ne0 (Fin.ext h)
          omega
        refine ⟨⟨j₀.val - 2, by omega⟩, ?_⟩
        dsimp only [z]
        have heq : (⟨j₀.val - 2 + 2, by omega⟩ : Fin 10) = j₀ := by ext; simp; omega
        rw [heq]; exact hj₀
    rw [eq_append_1_8 w hw0]
    rcases PolarBox.exists_mem_upperHalfQuad (le_of_lt hle) (hdisk 1).2 him with hmem0 | hmem1
    · exact hQ0 v z (fun _ => hmem0) hz hord htail hout (fun hf => absurd hf (by decide))
    · exact hQ1 v z (fun _ => hmem1) hz hord htail hout (fun hf => absurd hf (by decide))

end DualSmale11
