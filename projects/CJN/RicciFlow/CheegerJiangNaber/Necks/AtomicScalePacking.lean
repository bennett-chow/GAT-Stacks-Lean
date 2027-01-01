/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.FinitePackingMass
import RicciFlow.CheegerJiangNaber.Necks.PackingBoundsContract
import RicciFlow.CheegerJiangNaber.Necks.RadiusTruncation

/-! Valid packing estimates at the atomic scales used by entropy Fubini.
The lower bound extends through the center atom. The upper bound needs a
comparable radius and an explicit spatial buffer, or a vanishing multiplier. -/

noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal NNReal
namespace CheegerJiangNaber
variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  {n k : ℕ} {δ : ℝ≥0} {η : ℝ} {p : X} {N : NeckGeometry n k δ η p} {B : ℝ}

/-- The lower packing bound extends to all positive local scales, because
below r_x the actual center atom supplies at least r^k. The upper bound has
no such extension. -/
theorem HasAdmissibleNeckPackingBounds.lower_at_all_local_scales
    (h : HasAdmissibleNeckPackingBounds N B) (hB : 1 ≤ B)
    (x : N.centers) (r : ℝ≥0) (hr : 0 < r) (hr1 : r ≤ 1)
    (hball : ball (x : X) (2 * (r : ℝ)) ⊆ ball p 2) :
    ENNReal.ofReal (B⁻¹ * (r : ℝ) ^ k) ≤
      neckPackingMeasure k N.centers N.radius (ball (x : X) r) := by
  by_cases hx : N.radius x ≤ r
  · exact (h.2 x r hr hx hr1 hball).1
  · have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
    have hxr : (r : ℝ) ≤ N.radius x := by exact_mod_cast (le_of_not_ge hx)
    have hcoef : B⁻¹ * (r : ℝ) ^ k ≤ (r : ℝ) ^ k := by
      have hi : B⁻¹ ≤ 1 := (inv_le_one₀ h.1).mpr hB
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hi (pow_nonneg hrR.le k)
    exact (ENNReal.ofReal_le_ofReal hcoef).trans
      (neckPackingMeasure_ball_lower_of_radius_floor k N.radius x hrR hrR hxr)

/-- S3 gives an upper bound at a scale comparable to the atom radius by
enlarging to 4r. The doubled enlarged ball must remain in the observation ball. -/
theorem HasAdmissibleNeckPackingBounds.upper_at_comparable_atomic_scale
    (h : HasAdmissibleNeckPackingBounds N B) (x : N.centers) (r : ℝ≥0)
    (hr : 0 < r) (hx : N.radius x ≤ 4 * r) (hr1 : 4 * r ≤ 1)
    (hball : ball (x : X) (8 * (r : ℝ)) ⊆ ball p 2) :
    neckPackingMeasure k N.centers N.radius (ball (x : X) r) ≤
      ENNReal.ofReal (B * (4 * (r : ℝ)) ^ k) := by
  have hb : ball (x : X) (2 * ((4 * r : ℝ≥0) : ℝ)) ⊆ ball p 2 := by
    simpa only [NNReal.coe_mul, NNReal.coe_ofNat, ← mul_assoc,
      show (2 : ℝ) * 4 = 8 by norm_num] using hball
  have hu := (h.2 x (4 * r) (by positivity) hx hr1 hb).2
  have hs : ball (x : X) (r : ℝ) ⊆ ball (x : X) (4 * (r : ℝ)) :=
    ball_subset_ball (by nlinarith [r.coe_nonneg])
  exact (measure_mono hs).trans (by simpa only [NNReal.coe_mul, NNReal.coe_ofNat] using hu)

/-- A truncated entropy difference kills the part where a comparable-radius
upper estimate is unavailable. The measure can be infinite before multiplying
by zero; no finiteness is assumed for this absorption. -/
theorem HasAdmissibleNeckPackingBounds.truncated_difference_mul_ball_le
    (h : HasAdmissibleNeckPackingBounds N B) (W : ℝ → X → ℝ)
    (x : N.centers) (r : ℝ≥0) (hr : 0 < r) (hr1 : 4 * r ≤ 1)
    (hball : ball (x : X) (8 * (r : ℝ)) ⊆ ball p 2) :
    neckPackingMeasure k N.centers N.radius (ball (x : X) r) *
      ENNReal.ofReal |radiusTruncatedFunction W N.extendedRadius ((r : ℝ) ^ 2 / 2) (x : X) -
        radiusTruncatedFunction W N.extendedRadius (2 * (r : ℝ) ^ 2) (x : X)| ≤
    ENNReal.ofReal (B * (4 * (r : ℝ)) ^ k) *
      ENNReal.ofReal |radiusTruncatedFunction W N.extendedRadius ((r : ℝ) ^ 2 / 2) (x : X) -
        radiusTruncatedFunction W N.extendedRadius (2 * (r : ℝ) ^ 2) (x : X)| := by
  by_cases hx : N.radius x ≤ 4 * r
  · exact mul_le_mul' (h.upper_at_comparable_atomic_scale x r hr hx hr1 hball) le_rfl
  · have hxR : 4 * (r : ℝ) ≤ N.radius x := by exact_mod_cast (le_of_not_ge hx)
    have hs := (sq_le_sq₀ (by positivity : 0 ≤ 4 * (r : ℝ))
      (N.radius x).coe_nonneg).mpr hxR
    have hcut : 2 * (r : ℝ) ^ 2 ≤ (N.extendedRadius (x : X) : ℝ) ^ 2 / 4 := by
      rw [N.extendedRadius_center]
      nlinarith [sq_nonneg (r : ℝ)]
    rw [radiusTruncatedFunction_dyadic_difference_eq_zero W N.extendedRadius hcut]
    simp only [ENNReal.ofReal_zero, mul_zero, le_refl]

/-- On the source's B_(31/16) buffer and dyadic range r<=1/32, a uniform
radius bound by 1/128 makes the weighted upper estimate valid at every scale.
Fine scales use an enlarged ball; coarse scales are already above every atom. -/
theorem HasAdmissibleNeckPackingBounds.truncated_difference_mul_ball_le_on_buffer
    (h : HasAdmissibleNeckPackingBounds N B) (W : ℝ → X → ℝ)
    (hsmall : ∀ x : N.centers, (N.radius x : ℝ) ≤ 1 / 128)
    (x : N.centers) (hx : (x : X) ∈ ball p (31 / 16))
    (r : ℝ≥0) (hr : 0 < r) (hrmax : (r : ℝ) ≤ 1 / 32) :
    neckPackingMeasure k N.centers N.radius (ball (x : X) r) *
      ENNReal.ofReal |radiusTruncatedFunction W N.extendedRadius ((r : ℝ) ^ 2 / 2) (x : X) -
        radiusTruncatedFunction W N.extendedRadius (2 * (r : ℝ) ^ 2) (x : X)| ≤
    ENNReal.ofReal (B * (4 * (r : ℝ)) ^ k) *
      ENNReal.ofReal |radiusTruncatedFunction W N.extendedRadius ((r : ℝ) ^ 2 / 2) (x : X) -
        radiusTruncatedFunction W N.extendedRadius (2 * (r : ℝ) ^ 2) (x : X)| := by
  have hbuffer {R : ℝ} (hR : R ≤ 1 / 16) : ball (x : X) R ⊆ ball p 2 := by
    intro y hy
    have hxp : dist (x : X) p < 31 / 16 := hx
    have hyx : dist y (x : X) < R := hy
    have ht := dist_triangle y (x : X) p
    change dist y p < 2
    linarith
  by_cases hf : (r : ℝ) ≤ 1 / 128
  · apply h.truncated_difference_mul_ball_le W x r hr
      (by exact_mod_cast (show 4 * (r : ℝ) ≤ 1 by linarith))
    exact hbuffer (by linarith)
  · have hxr : N.radius x ≤ r := by
      exact_mod_cast (hsmall x).trans (le_of_not_ge hf)
    have hr1 : r ≤ 1 := by exact_mod_cast (show (r : ℝ) ≤ 1 by linarith)
    have hu := (h.2 x r hr hxr hr1 (hbuffer (by linarith))).2
    apply mul_le_mul' _ le_rfl
    apply hu.trans (ENNReal.ofReal_le_ofReal _)
    apply mul_le_mul_of_nonneg_left _ h.1.le
    exact pow_le_pow_left₀ r.coe_nonneg (by nlinarith [r.coe_nonneg]) k

end CheegerJiangNaber
