/-
  DualSmale11/SchurCohn.lean

  Self-contained, pure-kernel Lean 4.36.0 complex analysis & algebraic certification engine:
    1. `min_modulus_closedBall`: Minimum Modulus Principle on `‖z‖ ≤ R`.
    2. `zero_free_and_lower_bound_of_homotopy`: Clopen-connectedness + Minimum Modulus
       homotopy theorem (zero winding numbers, zero Rouché API required).
    3. `schur_cohn_step` and **arbitrary-degree recursive** `schurCohnOk` / `schurCohn_zero_free`:
       Algebraic Schur-Cohn zero-freeness on `‖z‖ ≤ 1` for EVERY degree `d` (`d = 0..9, ...`).
    4. `poly_gt_one_on_disk_of_schur_sos`: Pure-kernel Fejér-Riesz / Circle SOS criterion
       (`‖P(u)‖^2 - c^2 = ∑_r ‖S_r(u)‖^2` on `‖u‖ = 1` + `schurCohnOk` ⇒ `1 < ‖P(u)‖` on `‖u‖ ≤ 1`).
    5. `poly_gt_one_of_center_and_perturbation`: Box-wide homotopy transfer from a single
       Schur-Cohn + circle-lower-bound check at the box center `P_c` plus a uniform circle
       perturbation bound `‖P(u) - P_c(u)‖ ≤ ε < δ`.
-/

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic

open scoped BigOperators
open Complex Metric Set Filter Topology

namespace DualSmale11

/-- **Minimum Modulus Principle on a closed disk `‖z‖ ≤ R`**:
    If `g : ℂ → ℂ` is entire, zero-free on `‖z‖ ≤ R` (`R > 0`), and satisfies `m ≤ ‖g z‖`
    on the boundary circle `‖z‖ = R` (`m > 0`), then `m ≤ ‖g z‖` on the entire closed disk `‖z‖ ≤ R`. -/
theorem min_modulus_closedBall {g : ℂ → ℂ} {R m : ℝ} (hR : 0 < R) (hm : 0 < m)
    (hg : Differentiable ℂ g)
    (hno : ∀ z : ℂ, ‖z‖ ≤ R → g z ≠ 0)
    (hbdy : ∀ z : ℂ, ‖z‖ = R → m ≤ ‖g z‖) :
    ∀ z : ℂ, ‖z‖ ≤ R → m ≤ ‖g z‖ := by
  have hcl : closure (ball (0 : ℂ) R) = closedBall (0 : ℂ) R :=
    closure_ball 0 (ne_of_gt hR)
  have hfr : frontier (ball (0 : ℂ) R) = sphere (0 : ℂ) R :=
    frontier_ball 0 (ne_of_gt hR)
  have hdiff : DiffContOnCl ℂ (fun z => (g z)⁻¹) (ball (0 : ℂ) R) := by
    refine ⟨?_, ?_⟩
    · intro z hz
      have hz_le : ‖z‖ ≤ R := by
        rw [mem_ball_zero_iff] at hz; exact le_of_lt hz
      exact (hg.differentiableAt.inv (hno z hz_le)).differentiableWithinAt
    · intro z hz
      rw [hcl, mem_closedBall_zero_iff] at hz
      exact (hg.continuous.continuousAt.inv₀ (hno z hz)).continuousWithinAt
  have hC : ∀ z ∈ frontier (ball (0 : ℂ) R), ‖(g z)⁻¹‖ ≤ m⁻¹ := by
    intro z hz
    rw [hfr, mem_sphere_zero_iff_norm] at hz
    rw [norm_inv]
    exact inv_anti₀ hm (hbdy z hz)
  intro z hz
  have hz_cl : z ∈ closure (ball (0 : ℂ) R) := by
    rw [hcl, mem_closedBall_zero_iff]; exact hz
  have hle := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff hC hz_cl
  rw [norm_inv] at hle
  have hgz_pos : 0 < ‖g z‖ := norm_pos_iff.mpr (hno z hz)
  exact (inv_le_inv₀ hgz_pos hm).mp hle

/-- **Homotopy Zero-Freeness and Uniform Lower Bound Theorem**:
    If `F : ℝ → ℂ → ℂ` is jointly continuous, entire in `z` for each `t ∈ [0, 1]`,
    zero-free on `‖z‖ ≤ R` at `t = 0`, and satisfies `m ≤ ‖F t z‖` (`m > 0`) for all
    `t ∈ [0, 1]` and all boundary points `‖z‖ = R`, then `m ≤ ‖F t z‖` for ALL
    `t ∈ [0, 1]` and ALL `‖z‖ ≤ R`. -/
theorem zero_free_and_lower_bound_of_homotopy {F : ℝ → ℂ → ℂ} {R m : ℝ}
    (hR : 0 < R) (hm : 0 < m)
    (hcont : Continuous (Function.uncurry F))
    (hdiff : ∀ t ∈ Icc (0 : ℝ) 1, Differentiable ℂ (F t))
    (h0 : ∀ z : ℂ, ‖z‖ ≤ R → F 0 z ≠ 0)
    (hbdy : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ = R → m ≤ ‖F t z‖) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ ≤ R → m ≤ ‖F t z‖ := by
  let I := Icc (0 : ℝ) 1
  let S : Set I := {t | ∀ z : ℂ, ‖z‖ ≤ R → F t.1 z ≠ 0}
  have hS_eq : S = {t : I | ∀ z : ℂ, ‖z‖ ≤ R → m ≤ ‖F t.1 z‖} := by
    ext t
    constructor
    · intro ht
      exact min_modulus_closedBall hR hm (hdiff t.1 t.2) ht (hbdy t.1 t.2)
    · intro ht z hz hzero
      have hle := ht z hz
      rw [hzero, norm_zero] at hle
      linarith
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    have : {t : I | ∀ z : ℂ, ‖z‖ ≤ R → m ≤ ‖F t.1 z‖} =
        ⋂ z ∈ closedBall (0 : ℂ) R, {t : I | m ≤ ‖F t.1 z‖} := by
      ext t; simp
    rw [this]
    refine isClosed_biInter fun z _ => ?_
    have hcz : Continuous (fun t : I => ‖F t.1 z‖) :=
      (hcont.comp (continuous_subtype_val.prodMk continuous_const)).norm
    exact isClosed_le continuous_const hcz
  have hS_open : IsOpen S := by
    rw [← isClosed_compl_iff]
    have : CompactSpace (closedBall (0 : ℂ) R) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall 0 R)
    let Z : Set (I × closedBall (0 : ℂ) R) := {p | F p.1.1 p.2.1 = 0}
    have hZ_closed : IsClosed Z := by
      have hcp : Continuous (fun p : I × closedBall (0 : ℂ) R => F p.1.1 p.2.1) :=
        hcont.comp ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))
      exact isClosed_eq hcp continuous_const
    have hcompl : Sᶜ = Prod.fst '' Z := by
      ext t
      constructor
      · intro ht
        simp only [S, mem_compl_iff, mem_ofPred_eq, not_forall, not_not] at ht
        rcases ht with ⟨z, hz, hfz⟩
        exact ⟨⟨t, ⟨z, mem_closedBall_zero_iff.mpr hz⟩⟩, hfz, rfl⟩
      · rintro ⟨⟨t', ⟨z, hz⟩⟩, hfz, rfl⟩
        simp only [S, mem_compl_iff, mem_ofPred_eq, not_forall, not_not]
        exact ⟨z, mem_closedBall_zero_iff.mp hz, hfz⟩
    rw [hcompl]
    exact isClosedMap_fst_of_compactSpace Z hZ_closed
  have hS_ne : S.Nonempty := ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, h0⟩
  have : ConnectedSpace I := Subtype.connectedSpace (isConnected_Icc zero_le_one)
  have hS_univ : S = univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ hS_ne
  intro t ht z hz
  have hmem : (⟨t, ht⟩ : I) ∈ S := by rw [hS_univ]; trivial
  rw [hS_eq] at hmem
  exact hmem z hz

/-- Evaluate a complex polynomial represented by its coefficient vector `a : Fin (d + 1) → ℂ`. -/
def evalCoeffVec {d : ℕ} (a : Fin (d + 1) → ℂ) (z : ℂ) : ℂ :=
  ∑ k : Fin (d + 1), a k * z ^ (k : ℕ)

lemma continuous_evalCoeffVec {d : ℕ} (a : Fin (d + 1) → ℂ) :
    Continuous (evalCoeffVec a) := by
  unfold evalCoeffVec
  fun_prop

lemma differentiable_evalCoeffVec {d : ℕ} (a : Fin (d + 1) → ℂ) :
    Differentiable ℂ (evalCoeffVec a) := fun _ =>
  DifferentiableAt.fun_sum fun _ _ => (differentiableAt_const _).mul (differentiableAt_pow _)

/-- One Schur-Cohn reduction step on coefficient vectors: maps degree `d + 1` to degree `d`. -/
def schurCohnNext {d : ℕ} (a : Fin (d + 2) → ℂ) : Fin (d + 1) → ℂ :=
  fun k => starRingEnd ℂ (a 0) * a k.castSucc - a (Fin.last (d + 1)) * starRingEnd ℂ (a k.rev.succ)

/-- **Schur-Cohn Reduction Step (Arbitrary Degree `d + 1`)**:
    If `‖a_{d+1}‖ < ‖a_0‖` and `schurCohnNext a` has no zeros on `‖z‖ ≤ 1`,
    then `a` has no zeros on `‖z‖ ≤ 1`. -/
theorem schur_cohn_step {d : ℕ} (a : Fin (d + 2) → ℂ)
    (hnorm : ‖a (Fin.last (d + 1))‖ < ‖a 0‖)
    (hTP : ∀ z : ℂ, ‖z‖ ≤ 1 → evalCoeffVec (schurCohnNext a) z ≠ 0) :
    ∀ z : ℂ, ‖z‖ ≤ 1 → evalCoeffVec a z ≠ 0 := by
  let P : ℂ → ℂ := evalCoeffVec a
  let Pstar : ℂ → ℂ := fun z => ∑ k : Fin (d + 2), starRingEnd ℂ (a k.rev) * z ^ (k : ℕ)
  let TP : ℂ → ℂ := evalCoeffVec (schurCohnNext a)
  have hTP_eq : ∀ z : ℂ, TP z = starRingEnd ℂ (a 0) * P z - a (Fin.last (d + 1)) * Pstar z := by
    intro z
    have hP_split : P z = (∑ i : Fin (d + 1), a i.castSucc * z ^ (i : ℕ)) +
        a (Fin.last (d + 1)) * z ^ (d + 1) := by
      dsimp only [P, evalCoeffVec]
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
    have hPs_split : Pstar z = (∑ i : Fin (d + 1), starRingEnd ℂ (a i.rev.succ) * z ^ (i : ℕ)) +
        starRingEnd ℂ (a 0) * z ^ (d + 1) := by
      dsimp only [Pstar]
      rw [Fin.sum_univ_castSucc]
      have hlast_rev : (Fin.last (d + 1)).rev = 0 := Fin.rev_last (d + 1)
      have hcast_rev : ∀ k : Fin (d + 1), k.castSucc.rev = k.rev.succ := by
        intro k; ext; simp [Fin.val_rev]; omega
      simp_rw [hlast_rev, hcast_rev, Fin.val_castSucc, Fin.val_last]
    rw [hP_split, hPs_split]
    dsimp only [TP, evalCoeffVec, schurCohnNext]
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    have hkill : starRingEnd ℂ (a 0) * (a (Fin.last (d + 1)) * z ^ (d + 1)) -
        a (Fin.last (d + 1)) * (starRingEnd ℂ (a 0) * z ^ (d + 1)) = 0 := by ring
    symm
    calc
      (∑ i : Fin (d + 1), starRingEnd ℂ (a 0) * (a i.castSucc * z ^ (i : ℕ)) +
          starRingEnd ℂ (a 0) * (a (Fin.last (d + 1)) * z ^ (d + 1))) -
        (∑ i : Fin (d + 1), a (Fin.last (d + 1)) * (starRingEnd ℂ (a i.rev.succ) * z ^ (i : ℕ)) +
          a (Fin.last (d + 1)) * (starRingEnd ℂ (a 0) * z ^ (d + 1)))
        = (∑ i : Fin (d + 1), starRingEnd ℂ (a 0) * (a i.castSucc * z ^ (i : ℕ)) -
           ∑ i : Fin (d + 1), a (Fin.last (d + 1)) * (starRingEnd ℂ (a i.rev.succ) * z ^ (i : ℕ))) +
          (starRingEnd ℂ (a 0) * (a (Fin.last (d + 1)) * z ^ (d + 1)) -
           a (Fin.last (d + 1)) * (starRingEnd ℂ (a 0) * z ^ (d + 1))) := by ring
      _ = ∑ i : Fin (d + 1), (starRingEnd ℂ (a 0) * a i.castSucc -
            a (Fin.last (d + 1)) * starRingEnd ℂ (a i.rev.succ)) * z ^ (i : ℕ) := by
          rw [hkill, add_zero, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro i _; ring
  have hPstar_norm : ∀ z : ℂ, ‖z‖ = 1 → ‖Pstar z‖ = ‖P z‖ := by
    intro z hz
    have hz_ne : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; norm_num at hz
    have hz_conj : starRingEnd ℂ z = z⁻¹ := by
      have hmul : z * starRingEnd ℂ z = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
      exact eq_inv_of_mul_eq_one_right hmul
    have h_id : Pstar z = z ^ (d + 1) * starRingEnd ℂ (P z) := by
      dsimp only [Pstar, P, evalCoeffVec]
      rw [map_sum, Finset.mul_sum]
      refine (Fintype.sum_equiv Fin.revPerm _ _ ?_).symm
      intro k
      simp only [Fin.revPerm_apply, map_mul, map_pow, hz_conj]
      have hk : (k : ℕ) ≤ d + 1 := Nat.le_of_lt_succ k.2
      have hrev_val : (k.rev : ℕ) = d + 1 - (k : ℕ) := by simp [Fin.rev]
      rw [hrev_val]
      have hpow : z ^ (d + 1) * (z⁻¹) ^ (k : ℕ) = z ^ (d + 1 - (k : ℕ)) := by
        rw [inv_pow, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero _ hz_ne), ← pow_add,
          Nat.sub_add_cancel hk]
      calc
        z ^ (d + 1) * (starRingEnd ℂ (a k) * (z⁻¹) ^ (k : ℕ))
          = starRingEnd ℂ (a k) * (z ^ (d + 1) * (z⁻¹) ^ (k : ℕ)) := by ring
        _ = starRingEnd ℂ (a k) * z ^ (d + 1 - (k : ℕ)) := by rw [hpow]
        _ = starRingEnd ℂ (a k.rev.rev) * z ^ (d + 1 - (k : ℕ)) := by rw [Fin.rev_rev]
    rw [h_id, norm_mul, norm_pow, hz, one_pow, one_mul, Complex.norm_conj]
  have hsp_comp : IsCompact (sphere (0 : ℂ) 1) := isCompact_sphere 0 1
  have hsp_ne : (sphere (0 : ℂ) 1).Nonempty := ⟨1, by simp⟩
  have hTP_cont : Continuous TP := continuous_evalCoeffVec _
  rcases hsp_comp.exists_isMinOn hsp_ne hTP_cont.norm.continuousOn with ⟨z0, hz0_mem, hz0_min⟩
  have hz0_norm : ‖z0‖ = 1 := mem_sphere_zero_iff_norm.mp hz0_mem
  have hm_TP_pos : 0 < ‖TP z0‖ := norm_pos_iff.mpr (hTP z0 (le_of_eq hz0_norm))
  let F : ℝ → ℂ → ℂ := fun t z =>
    starRingEnd ℂ (a 0) * P z - ((1 - t : ℝ) : ℂ) * a (Fin.last (d + 1)) * Pstar z
  have hgap : 0 < ‖a 0‖ - ‖a (Fin.last (d + 1))‖ := sub_pos.mpr hnorm
  have hsum_pos : 0 < ‖a 0‖ + ‖a (Fin.last (d + 1))‖ := by linarith [norm_nonneg (a (Fin.last (d + 1)))]
  set m : ℝ := (‖a 0‖ - ‖a (Fin.last (d + 1))‖) / (‖a 0‖ + ‖a (Fin.last (d + 1))‖) * ‖TP z0‖
  have hm_pos : 0 < m := mul_pos (div_pos hgap hsum_pos) hm_TP_pos
  have hP_cont : Continuous P := continuous_evalCoeffVec _
  have hPstar_cont : Continuous Pstar := by dsimp only [Pstar]; fun_prop
  have hP_diff : Differentiable ℂ P := differentiable_evalCoeffVec _
  have hPstar_diff : Differentiable ℂ Pstar := fun _ =>
    DifferentiableAt.fun_sum fun _ _ => (differentiableAt_const _).mul (differentiableAt_pow _)
  have hF_cont : Continuous (Function.uncurry F) := by
    dsimp only [Function.uncurry, F]
    refine (continuous_const.mul (hP_cont.comp continuous_snd)).sub ?_
    refine ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).mul continuous_const).mul
      (hPstar_cont.comp continuous_snd)
  have hF_diff : ∀ t ∈ Icc (0 : ℝ) 1, Differentiable ℂ (F t) := fun t _ =>
    (hP_diff.const_mul _).sub (hPstar_diff.const_mul _)
  have hF0 : ∀ z : ℂ, ‖z‖ ≤ 1 → F 0 z ≠ 0 := by
    intro z hz
    have hEq : F 0 z = TP z := by
      dsimp only [F]; rw [hTP_eq z]; push_cast; ring
    rw [hEq]; exact hTP z hz
  have hFbdy : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ = 1 → m ≤ ‖F t z‖ := by
    intro t ht z hz
    have hPs := hPstar_norm z hz
    have hTP_le : ‖TP z‖ ≤ (‖a 0‖ + ‖a (Fin.last (d + 1))‖) * ‖P z‖ := by
      rw [hTP_eq z]
      calc
        ‖starRingEnd ℂ (a 0) * P z - a (Fin.last (d + 1)) * Pstar z‖
          ≤ ‖starRingEnd ℂ (a 0) * P z‖ + ‖a (Fin.last (d + 1)) * Pstar z‖ := norm_sub_le _ _
        _ = ‖a 0‖ * ‖P z‖ + ‖a (Fin.last (d + 1))‖ * ‖P z‖ := by
          rw [norm_mul, norm_mul, Complex.norm_conj, hPs]
        _ = (‖a 0‖ + ‖a (Fin.last (d + 1))‖) * ‖P z‖ := by ring
    have hTP_ge : ‖TP z0‖ ≤ ‖TP z‖ := hz0_min (mem_sphere_zero_iff_norm.mpr hz)
    have h1mt_le : ‖((1 - t : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.2])]; linarith [ht.1]
    have hFt_ge : (‖a 0‖ - ‖a (Fin.last (d + 1))‖) * ‖P z‖ ≤ ‖F t z‖ := by
      dsimp only [F]
      have htri := norm_sub_norm_le (starRingEnd ℂ (a 0) * P z)
        (((1 - t : ℝ) : ℂ) * a (Fin.last (d + 1)) * Pstar z)
      rw [norm_mul, Complex.norm_conj, norm_mul, norm_mul, hPs] at htri
      have hterm : ‖((1 - t : ℝ) : ℂ)‖ * ‖a (Fin.last (d + 1))‖ * ‖P z‖ ≤ ‖a (Fin.last (d + 1))‖ * ‖P z‖ := by
        have hnn : 0 ≤ ‖a (Fin.last (d + 1))‖ * ‖P z‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
        nlinarith
      linarith
    have hPz_ge : ‖TP z0‖ / (‖a 0‖ + ‖a (Fin.last (d + 1))‖) ≤ ‖P z‖ :=
      (div_le_iff₀ hsum_pos).mpr (by linarith)
    calc
      m = (‖a 0‖ - ‖a (Fin.last (d + 1))‖) * (‖TP z0‖ / (‖a 0‖ + ‖a (Fin.last (d + 1))‖)) := by
        dsimp only [m]; ring
      _ ≤ (‖a 0‖ - ‖a (Fin.last (d + 1))‖) * ‖P z‖ := mul_le_mul_of_nonneg_left hPz_ge (le_of_lt hgap)
      _ ≤ ‖F t z‖ := hFt_ge
  have hall := zero_free_and_lower_bound_of_homotopy zero_lt_one hm_pos hF_cont hF_diff hF0 hFbdy
  intro z hz hPz0
  have hPz0' : P z = 0 := hPz0
  have h1 := hall 1 (right_mem_Icc.mpr zero_le_one) z hz
  have hF1 : F 1 z = starRingEnd ℂ (a 0) * P z := by
    dsimp only [F]; push_cast; ring
  rw [hF1, hPz0', mul_zero, norm_zero] at h1
  linarith

/-- Recursive arbitrary-degree Schur-Cohn predicate for `a : Fin (d + 1) → ℂ`. -/
def schurCohnOk : ∀ {d : ℕ}, (Fin (d + 1) → ℂ) → Prop
  | 0, a => a 0 ≠ 0
  | _ + 1, a => ‖a (Fin.last _)‖ < ‖a 0‖ ∧ schurCohnOk (schurCohnNext a)

/-- **Arbitrary-Degree Recursive Schur-Cohn Theorem**:
    For ANY degree `d : ℕ` (including `d = 5, 6, 7, 8, 9` for degree 11),
    `schurCohnOk a` implies `evalCoeffVec a z ≠ 0` for all `‖z‖ ≤ 1`. -/
theorem schurCohn_zero_free : ∀ {d : ℕ} (a : Fin (d + 1) → ℂ),
    schurCohnOk a → ∀ z : ℂ, ‖z‖ ≤ 1 → evalCoeffVec a z ≠ 0
  | 0, a, hok, z, _ => by
      dsimp only [evalCoeffVec]
      simpa [schurCohnOk] using hok
  | _ + 1, a, ⟨hnorm, hnext⟩, z, hz =>
      schur_cohn_step a hnorm (schurCohn_zero_free (schurCohnNext a) hnext) z hz

/-- **Pure-Kernel Circle SOS Lower Bound Criterion (Fejér-Riesz Certificate)**:
    If `c > 0` and on the unit circle `‖u‖ = 1` we have a finite sum-of-squares decomposition
    `‖P u‖ ^ 2 - c ^ 2 = ∑ r : Fin L, ‖S r u‖ ^ 2`, then `c ≤ ‖P u‖` for all `‖u‖ = 1`. -/
theorem circle_lower_bound_of_sos {L : ℕ} {P : ℂ → ℂ} {S : Fin L → ℂ → ℂ} {c : ℝ}
    (hsos : ∀ u : ℂ, ‖u‖ = 1 → ‖P u‖ ^ 2 - c ^ 2 = ∑ r : Fin L, ‖S r u‖ ^ 2) :
    ∀ u : ℂ, ‖u‖ = 1 → c ≤ ‖P u‖ := by
  intro u hu
  have hsum_nn : 0 ≤ ∑ r : Fin L, ‖S r u‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hsq : c ^ 2 ≤ ‖P u‖ ^ 2 := by linarith [hsos u hu]
  nlinarith only [hsq, norm_nonneg (P u)]

/-- **Combined Schur-Cohn + Circle SOS Closure Theorem on the Closed Unit Disk**:
    If `schurCohnOk a` holds and `‖evalCoeffVec a u‖ ^ 2 - c ^ 2 = ∑ r, ‖S r u‖ ^ 2`
    on `‖u‖ = 1` with `1 < c`, then `1 < ‖evalCoeffVec a z‖` for ALL `‖z‖ ≤ 1`. -/
theorem poly_gt_one_on_disk_of_schur_sos {d L : ℕ} (a : Fin (d + 1) → ℂ)
    (S : Fin L → ℂ → ℂ) {c : ℝ} (hc : 1 < c)
    (hschur : schurCohnOk a)
    (hsos : ∀ u : ℂ, ‖u‖ = 1 → ‖evalCoeffVec a u‖ ^ 2 - c ^ 2 = ∑ r : Fin L, ‖S r u‖ ^ 2) :
    ∀ z : ℂ, ‖z‖ ≤ 1 → 1 < ‖evalCoeffVec a z‖ := by
  have hmin := min_modulus_closedBall zero_lt_one (by linarith) (differentiable_evalCoeffVec a)
    (schurCohn_zero_free a hschur) (circle_lower_bound_of_sos hsos)
  intro z hz
  exact lt_of_lt_of_le hc (hmin z hz)

/-- **Center-to-Box Homotopy Transfer Theorem**:
    Given a center polynomial `a_c : Fin (d + 1) → ℂ` and any perturbed polynomial `a : Fin (d + 1) → ℂ`:
    if `a_c` is Schur-Cohn zero-free on `‖z‖ ≤ 1`, satisfies `c ≤ ‖evalCoeffVec a_c u‖` on `‖u‖ = 1`,
    and `‖evalCoeffVec a u - evalCoeffVec a_c u‖ ≤ ε` on `‖u‖ = 1` with `1 + ε < c`,
    then `1 < ‖evalCoeffVec a z‖` for ALL `‖z‖ ≤ 1` (with zero Schur-Cohn needed at `a`!). -/
theorem poly_gt_one_of_center_and_perturbation {d : ℕ} (a_c a : Fin (d + 1) → ℂ)
    {c ε : ℝ} (_hε : 0 ≤ ε) (hmargin : 1 + ε < c)
    (hschur : schurCohnOk a_c)
    (hcenter_bdy : ∀ u : ℂ, ‖u‖ = 1 → c ≤ ‖evalCoeffVec a_c u‖)
    (hpert_bdy : ∀ u : ℂ, ‖u‖ = 1 → ‖evalCoeffVec a u - evalCoeffVec a_c u‖ ≤ ε) :
    ∀ z : ℂ, ‖z‖ ≤ 1 → 1 < ‖evalCoeffVec a z‖ := by
  let F : ℝ → ℂ → ℂ := fun t z =>
    evalCoeffVec a_c z + (t : ℂ) * (evalCoeffVec a z - evalCoeffVec a_c z)
  have hcont : Continuous (Function.uncurry F) := by
    dsimp only [Function.uncurry, F]
    have hc1 : Continuous (fun p : ℝ × ℂ => evalCoeffVec a_c p.2) :=
      (continuous_evalCoeffVec a_c).comp continuous_snd
    have hc2 : Continuous (fun p : ℝ × ℂ => evalCoeffVec a p.2) :=
      (continuous_evalCoeffVec a).comp continuous_snd
    have hct : Continuous (fun p : ℝ × ℂ => (p.1 : ℂ)) :=
      Complex.continuous_ofReal.comp continuous_fst
    exact hc1.add (hct.mul (hc2.sub hc1))
  have hdiff : ∀ t ∈ Icc (0 : ℝ) 1, Differentiable ℂ (F t) := fun t _ =>
    (differentiable_evalCoeffVec a_c).add
      (((differentiable_evalCoeffVec a).sub (differentiable_evalCoeffVec a_c)).const_mul (t : ℂ))
  have h0 : ∀ z : ℂ, ‖z‖ ≤ 1 → F 0 z ≠ 0 := by
    intro z hz
    have hF0 : F 0 z = evalCoeffVec a_c z := by dsimp only [F]; simp
    rw [hF0]; exact schurCohn_zero_free a_c hschur z hz
  have hbdy : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u : ℂ, ‖u‖ = 1 → (c - ε) ≤ ‖F t u‖ := by
    intro t ht u hu
    dsimp only [F]
    have htri := norm_sub_norm_le (evalCoeffVec a_c u)
      (-((t : ℂ) * (evalCoeffVec a u - evalCoeffVec a_c u)))
    rw [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1] at htri
    have htp : t * ‖evalCoeffVec a u - evalCoeffVec a_c u‖ ≤ ε := by
      have h1 := hpert_bdy u hu
      nlinarith only [ht.1, ht.2, h1, norm_nonneg (evalCoeffVec a u - evalCoeffVec a_c u)]
    linarith [hcenter_bdy u hu, htri, htp]
  have hall := zero_free_and_lower_bound_of_homotopy zero_lt_one (by linarith : 0 < c - ε)
    hcont hdiff h0 hbdy
  intro z hz
  have h1 := hall 1 (right_mem_Icc.mpr zero_le_one) z hz
  have hF1 : F 1 z = evalCoeffVec a z := by dsimp only [F]; simp
  rw [hF1] at h1
  linarith

end DualSmale11
