/-
  DualSmale11/PolarBox.lean

  Self-contained, zero-trigonometry, pure-kernel Lean 4.36.0 formalization of the
  stereographic `PolarBox` coordinate geometry used by our Rust solver (`rust/src/types.rs`):
    1. Stereographic unit-circle parameterization `stereoUnit t = ((1 - t^2) + 2 i t) / (1 + t^2)`
       and quarter-turn rotation `rotQ q = I^q` (`q : Fin 4`).
    2. Exact surjectivity onto the closed upper half-annulus (`q ∈ {0, 1}`) and full closed
       annulus (`q : Fin 4`) without any transcendental functions.
    3. Exact Polar Law of Cosines and the exact Rust `center_and_radius_f64` Euclidean ball
       enclosure `‖w - B.center‖ ≤ B.radius`, plus `dist_to_one_bounds`.
    4. Exact radial and angular bisection covering lemmas (`splitR_cover`, `splitT_cover`)
       and `nr × nt` uniform grid covering (`grid_cover`).
-/

import DualSmale11.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

open scoped BigOperators
open Complex

namespace DualSmale11

/-- Quarter-turn rotation `I^q` for quadrant `q : Fin 4`, matching `rot_q_f64` in `types.rs`. -/
noncomputable def rotQ (q : Fin 4) : ℂ :=
  match q.val with
  | 0 => 1
  | 1 => Complex.I
  | 2 => -1
  | _ => -Complex.I

lemma normSq_rotQ (q : Fin 4) : Complex.normSq (rotQ q) = 1 := by
  fin_cases q <;> simp [rotQ, Complex.normSq_apply]

lemma norm_rotQ (q : Fin 4) : ‖rotQ q‖ = 1 := by
  have h : ‖rotQ q‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, normSq_rotQ]
  nlinarith [norm_nonneg (rotQ q)]

/-- Zero-trigonometry stereographic parameterization of the first-quadrant unit arc
    `t ↦ ((1 - t^2) + 2 i t) / (1 + t^2)` for `t ∈ [0, 1]`. -/
noncomputable def stereoUnit (t : ℝ) : ℂ :=
  ⟨(1 - t ^ 2) / (1 + t ^ 2), (2 * t) / (1 + t ^ 2)⟩

lemma normSq_stereoUnit (t : ℝ) : Complex.normSq (stereoUnit t) = 1 := by
  have hpos : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
  simp only [stereoUnit, Complex.normSq_apply]
  field_simp [hpos]
  ring

lemma norm_stereoUnit (t : ℝ) : ‖stereoUnit t‖ = 1 := by
  have h : ‖stereoUnit t‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, normSq_stereoUnit]
  nlinarith [norm_nonneg (stereoUnit t)]

/-- Exact chord length squared between `stereoUnit t` and `stereoUnit t₀`. -/
lemma normSq_stereoUnit_sub (t t₀ : ℝ) :
    Complex.normSq (stereoUnit t - stereoUnit t₀) =
      4 * (t - t₀) ^ 2 / ((1 + t ^ 2) * (1 + t₀ ^ 2)) := by
  have h1 : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
  have h2 : (1 + t₀ ^ 2 : ℝ) ≠ 0 := by positivity
  simp only [stereoUnit, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  field_simp [h1, h2]
  ring

/-- Polar Law of Cosines: for unit complex numbers `u, u₀` and real radii `r, r₀`,
    `‖r u - r₀ u₀‖² = (r - r₀)² + r r₀ ‖u - u₀‖²`. -/
lemma normSq_polar_sub {r r₀ : ℝ} {u u₀ : ℂ}
    (hu : Complex.normSq u = 1) (hu₀ : Complex.normSq u₀ = 1) :
    Complex.normSq ((r : ℂ) * u - (r₀ : ℂ) * u₀) =
      (r - r₀) ^ 2 + r * r₀ * Complex.normSq (u - u₀) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at hu hu₀ ⊢
  linear_combination (r ^ 2 - r * r₀) * hu + (r₀ ^ 2 - r * r₀) * hu₀

/-- Exact first-quadrant surjectivity of stereographic polar coordinates (zero trigonometry!). -/
lemma exists_stereo_firstQuad {z : ℂ} (hre : 0 ≤ z.re) (him : 0 ≤ z.im) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = (‖z‖ : ℂ) * stereoUnit t := by
  by_cases hz : z = 0
  · refine ⟨0, le_rfl, zero_le_one, ?_⟩
    subst hz
    simp [stereoUnit]
  · have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hnorm_ne : ‖z‖ ≠ 0 := ne_of_gt hnorm_pos
    set u_re : ℝ := z.re / ‖z‖
    set u_im : ℝ := z.im / ‖z‖
    have hu_re_nn : 0 ≤ u_re := div_nonneg hre (le_of_lt hnorm_pos)
    have hu_im_nn : 0 ≤ u_im := div_nonneg him (le_of_lt hnorm_pos)
    have hu_sq : u_re ^ 2 + u_im ^ 2 = 1 := by
      dsimp only [u_re, u_im]
      have hns : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      field_simp [hnorm_ne]
      exact hns
    have hden_pos : 0 < 1 + u_re := by linarith
    have hden_ne : (1 + u_re : ℝ) ≠ 0 := ne_of_gt hden_pos
    set t : ℝ := u_im / (1 + u_re)
    have ht0 : 0 ≤ t := div_nonneg hu_im_nn (le_of_lt hden_pos)
    have ht1 : t ≤ 1 := by
      rw [div_le_one hden_pos]
      have hsq_le : u_im ^ 2 ≤ (1 + u_re) ^ 2 := by nlinarith
      nlinarith
    have h1t2 : 1 + t ^ 2 = 2 / (1 + u_re) := by
      dsimp only [t]
      field_simp [hden_ne]
      nlinarith [hu_sq]
    have hre_eq : (1 - t ^ 2) / (1 + t ^ 2) = u_re := by
      rw [h1t2]; dsimp only [t]
      field_simp [hden_ne]
      nlinarith [hu_sq]
    have him_eq : (2 * t) / (1 + t ^ 2) = u_im := by
      rw [h1t2]; dsimp only [t]
      field_simp [hden_ne]
    refine ⟨t, ht0, ht1, ?_⟩
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        stereoUnit, hre_eq]
      dsimp only [u_re]
      exact (mul_div_cancel₀ z.re hnorm_ne).symm
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        stereoUnit, him_eq]
      dsimp only [u_im]
      exact (mul_div_cancel₀ z.im hnorm_ne).symm

/-- Stereographic polar box `B = { r * I^q * stereoUnit t | r ∈ [rLo, rHi], t ∈ [tLo, tHi] }`,
    exact continuous counterpart of `PolarBox` in `rust/src/types.rs`. -/
structure PolarBox where
  q : Fin 4
  rLo : ℝ
  rHi : ℝ
  tLo : ℝ
  tHi : ℝ

namespace PolarBox

/-- Validity invariant of a `PolarBox`: `0 ≤ rLo ≤ rHi` and `0 ≤ tLo ≤ tHi ≤ 1`. -/
def Valid (B : PolarBox) : Prop :=
  0 ≤ B.rLo ∧ B.rLo ≤ B.rHi ∧ 0 ≤ B.tLo ∧ B.tLo ≤ B.tHi ∧ B.tHi ≤ 1

/-- Membership predicate `w ∈ B`. -/
def mem (B : PolarBox) (w : ℂ) : Prop :=
  ∃ r t : ℝ, B.rLo ≤ r ∧ r ≤ B.rHi ∧ B.tLo ≤ t ∧ t ≤ B.tHi ∧
    w = (r : ℂ) * rotQ B.q * stereoUnit t

/-- Full quadrant annulus `q ∈ Fin 4`, `r ∈ [rLo, rHi]`, `t ∈ [0, 1]`. -/
def fullQuad (q : Fin 4) (rLo rHi : ℝ) : PolarBox :=
  ⟨q, rLo, rHi, 0, 1⟩

lemma fullQuad_valid {q : Fin 4} {rLo rHi : ℝ} (h0 : 0 ≤ rLo) (hle : rLo ≤ rHi) :
    (fullQuad q rLo rHi).Valid :=
  ⟨h0, hle, le_rfl, zero_le_one, le_rfl⟩

/-- Exact box center matching `PolarBox::center_and_radius_f64` in `types.rs`. -/
noncomputable def center (B : PolarBox) : ℂ :=
  (((B.rLo + B.rHi) / 2 : ℝ) : ℂ) * rotQ B.q * stereoUnit ((B.tLo + B.tHi) / 2)

/-- Exact squared Euclidean radius bound matching `PolarBox::center_and_radius_f64` in `types.rs`:
    `dr² + 4 * rHi * r0 * dt² / ((1 + tLo²) * (1 + t0²))`. -/
noncomputable def radiusSq (B : PolarBox) : ℝ :=
  let r0 := (B.rLo + B.rHi) / 2
  let dr := (B.rHi - B.rLo) / 2
  let t0 := (B.tLo + B.tHi) / 2
  let dt := (B.tHi - B.tLo) / 2
  dr ^ 2 + 4 * B.rHi * r0 * dt ^ 2 / ((1 + B.tLo ^ 2) * (1 + t0 ^ 2))

/-- Exact Euclidean radius bound matching `PolarBox::center_and_radius_f64` in `types.rs`. -/
noncomputable def radius (B : PolarBox) : ℝ :=
  Real.sqrt B.radiusSq

lemma radiusSq_nonneg {B : PolarBox} (hB : B.Valid) : 0 ≤ B.radiusSq := by
  rcases hB with ⟨hr0, hrle, _, _, _⟩
  unfold radiusSq
  have hr_hi : 0 ≤ B.rHi := le_trans hr0 hrle
  have hr_mid : 0 ≤ (B.rLo + B.rHi) / 2 := by linarith
  have hden : 0 < (1 + B.tLo ^ 2) * (1 + ((B.tLo + B.tHi) / 2) ^ 2) := by positivity
  have hnum : 0 ≤ 4 * B.rHi * ((B.rLo + B.rHi) / 2) * ((B.tHi - B.tLo) / 2) ^ 2 := by positivity
  have hdiv : 0 ≤ 4 * B.rHi * ((B.rLo + B.rHi) / 2) * ((B.tHi - B.tLo) / 2) ^ 2 /
      ((1 + B.tLo ^ 2) * (1 + ((B.tLo + B.tHi) / 2) ^ 2)) :=
    div_nonneg hnum (le_of_lt hden)
  linarith [sq_nonneg ((B.rHi - B.rLo) / 2)]

lemma radius_nonneg (B : PolarBox) : 0 ≤ B.radius :=
  Real.sqrt_nonneg _

/-- Exact norm bounds for every point `w ∈ B`. -/
lemma mem_norm_bounds {B : PolarBox} (hB : B.Valid) {w : ℂ} (hw : B.mem w) :
    B.rLo ≤ ‖w‖ ∧ ‖w‖ ≤ B.rHi := by
  rcases hB with ⟨hr0, _, _, _, _⟩
  rcases hw with ⟨r, t, hrlo, hrhi, _, _, rfl⟩
  have hnw : ‖(r : ℂ) * rotQ B.q * stereoUnit t‖ = r := by
    rw [norm_mul, norm_mul, norm_rotQ, norm_stereoUnit, mul_one, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (le_trans hr0 hrlo)]
  rw [hnw]
  exact ⟨hrlo, hrhi⟩

/-- **EXACT EUCLIDEAN BALL ENCLOSURE THEOREM** (1-to-1 with `PolarBox::center_and_radius_f64`!):
    For every valid `PolarBox` `B` and every `w ∈ B`, `‖w - B.center‖ ≤ B.radius`. -/
theorem mem_norm_sub_center_le {B : PolarBox} (hB : B.Valid) {w : ℂ} (hw : B.mem w) :
    ‖w - B.center‖ ≤ B.radius := by
  rcases hB with ⟨hr0, hrle, ht0, htle, _⟩
  rcases hw with ⟨r, t, hrlo, hrhi, htlo, hthi, rfl⟩
  set r0 : ℝ := (B.rLo + B.rHi) / 2
  set dr : ℝ := (B.rHi - B.rLo) / 2
  set t0 : ℝ := (B.tLo + B.tHi) / 2
  set dt : ℝ := (B.tHi - B.tLo) / 2
  have hu : Complex.normSq (rotQ B.q * stereoUnit t) = 1 := by
    rw [map_mul, normSq_rotQ, normSq_stereoUnit, mul_one]
  have hu0 : Complex.normSq (rotQ B.q * stereoUnit t0) = 1 := by
    rw [map_mul, normSq_rotQ, normSq_stereoUnit, mul_one]
  have hrew : (r : ℂ) * rotQ B.q * stereoUnit t - B.center =
      (r : ℂ) * (rotQ B.q * stereoUnit t) - (r0 : ℂ) * (rotQ B.q * stereoUnit t0) := by
    unfold center; ring
  have hns_eq : Complex.normSq ((r : ℂ) * rotQ B.q * stereoUnit t - B.center) =
      (r - r0) ^ 2 + r * r0 * Complex.normSq (stereoUnit t - stereoUnit t0) := by
    rw [hrew, normSq_polar_sub hu hu0]
    have hdiff : rotQ B.q * stereoUnit t - rotQ B.q * stereoUnit t0 =
        rotQ B.q * (stereoUnit t - stereoUnit t0) := by ring
    rw [hdiff, map_mul, normSq_rotQ, one_mul]
  have hns_le : Complex.normSq ((r : ℂ) * rotQ B.q * stereoUnit t - B.center) ≤ B.radiusSq := by
    rw [hns_eq, normSq_stereoUnit_sub]
    unfold radiusSq
    have hr_sq : (r - r0) ^ 2 ≤ dr ^ 2 := by
      have h1 : -dr ≤ r - r0 := by dsimp only [r0, dr]; linarith
      have h2 : r - r0 ≤ dr := by dsimp only [r0, dr]; linarith
      nlinarith
    have ht_sq : (t - t0) ^ 2 ≤ dt ^ 2 := by
      have h1 : -dt ≤ t - t0 := by dsimp only [t0, dt]; linarith
      have h2 : t - t0 ≤ dt := by dsimp only [t0, dt]; linarith
      nlinarith
    have hr_nn : 0 ≤ r := le_trans hr0 hrlo
    have hr0_nn : 0 ≤ r0 := by dsimp only [r0]; linarith
    have hd_lo_pos : 0 < (1 + B.tLo ^ 2) * (1 + t0 ^ 2) := by positivity
    have hd_t_pos : 0 < (1 + t ^ 2) * (1 + t0 ^ 2) := by positivity
    have hd_le : (1 + B.tLo ^ 2) * (1 + t0 ^ 2) ≤ (1 + t ^ 2) * (1 + t0 ^ 2) := by
      have ht_sq_le : B.tLo ^ 2 ≤ t ^ 2 := by nlinarith
      nlinarith [sq_nonneg t0]
    have hfrac1 : 4 * (t - t0) ^ 2 / ((1 + t ^ 2) * (1 + t0 ^ 2)) ≤
        4 * dt ^ 2 / ((1 + B.tLo ^ 2) * (1 + t0 ^ 2)) := by
      calc 4 * (t - t0) ^ 2 / ((1 + t ^ 2) * (1 + t0 ^ 2))
          ≤ 4 * dt ^ 2 / ((1 + t ^ 2) * (1 + t0 ^ 2)) :=
            div_le_div_of_nonneg_right (by linarith) (le_of_lt hd_t_pos)
        _ ≤ 4 * dt ^ 2 / ((1 + B.tLo ^ 2) * (1 + t0 ^ 2)) :=
            div_le_div_of_nonneg_left (by positivity) hd_lo_pos hd_le
    have hprod : r * r0 * (4 * (t - t0) ^ 2 / ((1 + t ^ 2) * (1 + t0 ^ 2))) ≤
        B.rHi * r0 * (4 * dt ^ 2 / ((1 + B.tLo ^ 2) * (1 + t0 ^ 2))) := by
      calc r * r0 * (4 * (t - t0) ^ 2 / ((1 + t ^ 2) * (1 + t0 ^ 2)))
          ≤ r * r0 * (4 * dt ^ 2 / ((1 + B.tLo ^ 2) * (1 + t0 ^ 2))) :=
            mul_le_mul_of_nonneg_left hfrac1 (mul_nonneg hr_nn hr0_nn)
        _ ≤ B.rHi * r0 * (4 * dt ^ 2 / ((1 + B.tLo ^ 2) * (1 + t0 ^ 2))) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrhi hr0_nn) (by positivity)
    have hrew_rhs : B.rHi * r0 * (4 * dt ^ 2 / ((1 + B.tLo ^ 2) * (1 + t0 ^ 2))) =
        4 * B.rHi * r0 * dt ^ 2 / ((1 + B.tLo ^ 2) * (1 + t0 ^ 2)) := by ring
    dsimp only [r0, dr, t0, dt] at hr_sq hprod hrew_rhs ⊢
    linarith
  have hsq : ‖(r : ℂ) * rotQ B.q * stereoUnit t - B.center‖ ^ 2 ≤ B.radius ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, radius, Real.sq_sqrt (radiusSq_nonneg ⟨hr0, hrle, ht0, htle, by linarith⟩)]
    exact hns_le
  nlinarith [norm_nonneg ((r : ℂ) * rotQ B.q * stereoUnit t - B.center), radius_nonneg B]

/-- **EXACT STAGE-0 DISTANCE-TO-1 BOUNDS** (1-to-1 with `PolarBox::dist_to_one_bounds` in `types.rs`):
    `‖B.center - 1‖ - B.radius ≤ ‖w - 1‖ ≤ ‖B.center - 1‖ + B.radius`. -/
theorem mem_dist_to_one_bounds {B : PolarBox} (hB : B.Valid) {w : ℂ} (hw : B.mem w) :
    ‖B.center - 1‖ - B.radius ≤ ‖w - 1‖ ∧ ‖w - 1‖ ≤ ‖B.center - 1‖ + B.radius := by
  have hrad := mem_norm_sub_center_le hB hw
  constructor
  · have h1 : ‖B.center - 1‖ ≤ ‖w - 1‖ + ‖B.center - w‖ := by
      have heq : B.center - 1 = (w - 1) + (B.center - w) := by ring
      rw [heq]; exact norm_add_le _ _
    rw [norm_sub_rev B.center w] at h1
    linarith
  · have h2 : ‖w - 1‖ ≤ ‖B.center - 1‖ + ‖w - B.center‖ := by
      have heq : w - 1 = (B.center - 1) + (w - B.center) := by ring
      rw [heq]; exact norm_add_le _ _
    linarith

/-- Radial split at ANY midpoint `rMid ∈ [B.rLo, B.rHi]` (covers exact midpoint AND integer grid splits). -/
def splitR (B : PolarBox) (rMid : ℝ) : PolarBox × PolarBox :=
  (⟨B.q, B.rLo, rMid, B.tLo, B.tHi⟩, ⟨B.q, rMid, B.rHi, B.tLo, B.tHi⟩)

/-- Angular split at ANY midpoint `tMid ∈ [B.tLo, B.tHi]`. -/
def splitT (B : PolarBox) (tMid : ℝ) : PolarBox × PolarBox :=
  (⟨B.q, B.rLo, B.rHi, B.tLo, tMid⟩, ⟨B.q, B.rLo, B.rHi, tMid, B.tHi⟩)

lemma splitR_valid {B : PolarBox} (hB : B.Valid) {rMid : ℝ} (hlo : B.rLo ≤ rMid) (hhi : rMid ≤ B.rHi) :
    (B.splitR rMid).1.Valid ∧ (B.splitR rMid).2.Valid := by
  rcases hB with ⟨hr0, _, ht0, htle, ht1⟩
  exact ⟨⟨hr0, hlo, ht0, htle, ht1⟩, ⟨le_trans hr0 hlo, hhi, ht0, htle, ht1⟩⟩

lemma splitT_valid {B : PolarBox} (hB : B.Valid) {tMid : ℝ} (hlo : B.tLo ≤ tMid) (hhi : tMid ≤ B.tHi) :
    (B.splitT tMid).1.Valid ∧ (B.splitT tMid).2.Valid := by
  rcases hB with ⟨hr0, hrle, ht0, _, ht1⟩
  exact ⟨⟨hr0, hrle, ht0, hlo, le_trans hhi ht1⟩, ⟨hr0, hrle, le_trans ht0 hlo, hhi, ht1⟩⟩

theorem splitR_cover {B : PolarBox} (rMid : ℝ) {w : ℂ} (hw : B.mem w) :
    (B.splitR rMid).1.mem w ∨ (B.splitR rMid).2.mem w := by
  rcases hw with ⟨r, t, hrlo, hrhi, htlo, hthi, rfl⟩
  rcases le_total r rMid with h | h
  · left; exact ⟨r, t, hrlo, h, htlo, hthi, rfl⟩
  · right; exact ⟨r, t, h, hrhi, htlo, hthi, rfl⟩

theorem splitT_cover {B : PolarBox} (tMid : ℝ) {w : ℂ} (hw : B.mem w) :
    (B.splitT tMid).1.mem w ∨ (B.splitT tMid).2.mem w := by
  rcases hw with ⟨r, t, hrlo, hrhi, htlo, hthi, rfl⟩
  rcases le_total t tMid with h | h
  · left; exact ⟨r, t, hrlo, hrhi, htlo, h, rfl⟩
  · right; exact ⟨r, t, hrlo, hrhi, h, hthi, rfl⟩

/-- **EXACT FULL-ANNULUS COVER BY 4 QUADRANTS**:
    Every `w : ℂ` with `rLo ≤ ‖w‖ ≤ rHi` belongs to `fullQuad q rLo rHi` for some `q : Fin 4`. -/
theorem exists_mem_fullQuad {rLo rHi : ℝ} {w : ℂ} (hlo : rLo ≤ ‖w‖) (hhi : ‖w‖ ≤ rHi) :
    ∃ q : Fin 4, (fullQuad q rLo rHi).mem w := by
  rcases le_total 0 w.re with hre | hre <;> rcases le_total 0 w.im with him | him
  · -- Q0: re ≥ 0, im ≥ 0
    rcases exists_stereo_firstQuad hre him with ⟨t, ht0, ht1, hw⟩
    refine ⟨0, ‖w‖, t, hlo, hhi, ht0, ht1, ?_⟩
    simpa [fullQuad, rotQ] using hw
  · -- Q3: re ≥ 0, im ≤ 0 → multiply by `I` to rotate into Q0
    set z : ℂ := Complex.I * w
    have hz_re : 0 ≤ z.re := by simp [z]; linarith
    have hz_im : 0 ≤ z.im := by simp [z]; linarith
    have hz_norm : ‖z‖ = ‖w‖ := by simp [z]
    rcases exists_stereo_firstQuad hz_re hz_im with ⟨t, ht0, ht1, hz⟩
    refine ⟨3, ‖w‖, t, hlo, hhi, ht0, ht1, ?_⟩
    have hw_eq : w = (-Complex.I) * z := by
      dsimp only [z]; rw [← mul_assoc]; simp
    calc w = (-Complex.I) * z := hw_eq
      _ = (-Complex.I) * ((‖w‖ : ℂ) * stereoUnit t) := by rw [hz, hz_norm]
      _ = (‖w‖ : ℂ) * rotQ (fullQuad 3 rLo rHi).q * stereoUnit t := by simp [fullQuad, rotQ]; ring
  · -- Q1: re ≤ 0, im ≥ 0 → multiply by `-I` to rotate into Q0
    set z : ℂ := (-Complex.I) * w
    have hz_re : 0 ≤ z.re := by simp [z]; linarith
    have hz_im : 0 ≤ z.im := by simp [z]; linarith
    have hz_norm : ‖z‖ = ‖w‖ := by simp [z]
    rcases exists_stereo_firstQuad hz_re hz_im with ⟨t, ht0, ht1, hz⟩
    refine ⟨1, ‖w‖, t, hlo, hhi, ht0, ht1, ?_⟩
    have hw_eq : w = Complex.I * z := by
      dsimp only [z]; rw [← mul_assoc]; simp
    calc w = Complex.I * z := hw_eq
      _ = Complex.I * ((‖w‖ : ℂ) * stereoUnit t) := by rw [hz, hz_norm]
      _ = (‖w‖ : ℂ) * rotQ (fullQuad 1 rLo rHi).q * stereoUnit t := by simp [fullQuad, rotQ]; ring
  · -- Q2: re ≤ 0, im ≤ 0 → multiply by `-1` to rotate into Q0
    set z : ℂ := -w
    have hz_re : 0 ≤ z.re := by simp [z]; linarith
    have hz_im : 0 ≤ z.im := by simp [z]; linarith
    have hz_norm : ‖z‖ = ‖w‖ := by simp [z]
    rcases exists_stereo_firstQuad hz_re hz_im with ⟨t, ht0, ht1, hz⟩
    refine ⟨2, ‖w‖, t, hlo, hhi, ht0, ht1, ?_⟩
    have hw_eq : w = (-1 : ℂ) * z := by simp [z]
    calc w = (-1 : ℂ) * z := hw_eq
      _ = (-1 : ℂ) * ((‖w‖ : ℂ) * stereoUnit t) := by rw [hz, hz_norm]
      _ = (‖w‖ : ℂ) * rotQ (fullQuad 2 rLo rHi).q * stereoUnit t := by simp [fullQuad, rotQ]; ring

/-- **EXACT UPPER-HALF-ANNULUS COVER BY 2 QUADRANTS** (`q ∈ {0, 1}`):
    Every `w : ℂ` with `rLo ≤ ‖w‖ ≤ rHi` and `0 ≤ w.im` lies in `fullQuad 0` or `fullQuad 1`. -/
theorem exists_mem_upperHalfQuad {rLo rHi : ℝ} {w : ℂ}
    (hlo : rLo ≤ ‖w‖) (hhi : ‖w‖ ≤ rHi) (him : 0 ≤ w.im) :
    (fullQuad 0 rLo rHi).mem w ∨ (fullQuad 1 rLo rHi).mem w := by
  rcases le_total 0 w.re with hre | hre
  · left
    rcases exists_stereo_firstQuad hre him with ⟨t, ht0, ht1, hw⟩
    refine ⟨‖w‖, t, hlo, hhi, ht0, ht1, ?_⟩
    simpa [fullQuad, rotQ] using hw
  · right
    set z : ℂ := (-Complex.I) * w
    have hz_re : 0 ≤ z.re := by simp [z]; linarith
    have hz_im : 0 ≤ z.im := by simp [z]; linarith
    have hz_norm : ‖z‖ = ‖w‖ := by simp [z]
    rcases exists_stereo_firstQuad hz_re hz_im with ⟨t, ht0, ht1, hz⟩
    refine ⟨‖w‖, t, hlo, hhi, ht0, ht1, ?_⟩
    have hw_eq : w = Complex.I * z := by
      dsimp only [z]; rw [← mul_assoc]; simp
    calc w = Complex.I * z := hw_eq
      _ = Complex.I * ((‖w‖ : ℂ) * stereoUnit t) := by rw [hz, hz_norm]
      _ = (‖w‖ : ℂ) * rotQ (fullQuad 1 rLo rHi).q * stereoUnit t := by simp [fullQuad, rotQ]; ring

/-- **EXACT `nr × nt` GRID COVERING LEMMA** (1-to-1 with `split_grid` in `main.rs`):
    Any valid `PolarBox` `B` is covered by the `nr × nt` sub-boxes for `nr ≥ 1, nt ≥ 1`. -/
theorem grid_cover {B : PolarBox} (hB : B.Valid) {nr nt : ℕ} (hnr : 0 < nr) (hnt : 0 < nt)
    {w : ℂ} (hw : B.mem w) :
    ∃ (ir : Fin nr) (it : Fin nt),
      let rLo' := B.rLo + (B.rHi - B.rLo) * (ir.val : ℝ) / (nr : ℝ)
      let rHi' := B.rLo + (B.rHi - B.rLo) * ((ir.val + 1 : ℕ) : ℝ) / (nr : ℝ)
      let tLo' := B.tLo + (B.tHi - B.tLo) * (it.val : ℝ) / (nt : ℝ)
      let tHi' := B.tLo + (B.tHi - B.tLo) * ((it.val + 1 : ℕ) : ℝ) / (nt : ℝ)
      (⟨B.q, rLo', rHi', tLo', tHi'⟩ : PolarBox).mem w := by
  rcases hB with ⟨_, hrle, _, htle, _⟩
  rcases hw with ⟨r, t, hrlo, hrhi, htlo, hthi, rfl⟩
  -- Helper: any `x ∈ [a, b]` falls into one of `N ≥ 1` equal subintervals `[a + (b-a)*i/N, a + (b-a)*(i+1)/N]`
  have hsub : ∀ (N : ℕ) (hN : 0 < N) (a b x : ℝ), a ≤ b → a ≤ x → x ≤ b →
      ∃ i : Fin N,
        a + (b - a) * (i.val : ℝ) / (N : ℝ) ≤ x ∧
        x ≤ a + (b - a) * ((i.val + 1 : ℕ) : ℝ) / (N : ℝ) := by
    intro N hN a b x hab hax hxb
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    by_cases hba : b = a
    · subst hba
      refine ⟨⟨0, hN⟩, ?_, ?_⟩ <;> simp <;> linarith
    · have hba_pos : 0 < b - a := lt_of_le_of_ne (sub_nonneg.mpr hab) (Ne.symm (sub_ne_zero.mpr hba))
      set y : ℝ := (x - a) * (N : ℝ) / (b - a)
      have hy0 : 0 ≤ y := div_nonneg (mul_nonneg (by linarith) (le_of_lt hN_pos)) (le_of_lt hba_pos)
      have hyN : y ≤ (N : ℝ) := by
        dsimp only [y]
        rw [div_le_iff₀ hba_pos]
        nlinarith
      by_cases hy_eq : y = (N : ℝ)
      · refine ⟨⟨N - 1, by omega⟩, ?_, ?_⟩
        · have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
            rw [Nat.cast_sub hN, Nat.cast_one]
          have hxe : x = b := by
            dsimp only [y] at hy_eq
            have h1 : (x - a) * (N : ℝ) = (N : ℝ) * (b - a) := by
              have := (div_eq_iff (ne_of_gt hba_pos)).mp hy_eq; linarith
            nlinarith
          rw [hcast, hxe]
          have hdiv : (b - a) * ((N : ℝ) - 1) / (N : ℝ) ≤ b - a := by
            rw [div_le_iff₀ hN_pos]; nlinarith
          linarith
        · have hcast : ((N - 1 + 1 : ℕ) : ℝ) = (N : ℝ) := by
            have h1 : N - 1 + 1 = N := by omega
            exact_mod_cast h1
          rw [hcast, mul_div_cancel_right₀ _ (ne_of_gt hN_pos)]
          linarith
      · have hy_lt : y < (N : ℝ) := lt_of_le_of_ne hyN hy_eq
        set k : ℕ := Nat.floor y
        have hk_lt : k < N := (Nat.floor_lt hy0).mpr hy_lt
        have hk_le : (k : ℝ) ≤ y := Nat.floor_le hy0
        have hk_gt : y < ((k + 1 : ℕ) : ℝ) := by
          simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one y
        refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
        · have h1 : (b - a) * (k : ℝ) ≤ (x - a) * (N : ℝ) := by
            have := (le_div_iff₀ hba_pos).mp hk_le; linarith
          have h2 : (b - a) * (k : ℝ) / (N : ℝ) ≤ x - a := by
            rw [div_le_iff₀ hN_pos]; linarith
          linarith
        · have h1 : (x - a) * (N : ℝ) ≤ (b - a) * ((k + 1 : ℕ) : ℝ) := by
            have := (div_le_iff₀ hba_pos).mp (le_of_lt hk_gt); linarith
          have h2 : x - a ≤ (b - a) * ((k + 1 : ℕ) : ℝ) / (N : ℝ) := by
            rw [le_div_iff₀ hN_pos]; linarith
          linarith
  rcases hsub nr hnr B.rLo B.rHi r hrle hrlo hrhi with ⟨ir, hir1, hir2⟩
  rcases hsub nt hnt B.tLo B.tHi t htle htlo hthi with ⟨it, hit1, hit2⟩
  exact ⟨ir, it, r, t, hir1, hir2, hit1, hit2, rfl⟩

end PolarBox

end DualSmale11
