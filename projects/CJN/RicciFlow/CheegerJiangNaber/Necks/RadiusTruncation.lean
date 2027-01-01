/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.Basic
import RicciFlow.CheegerJiangNaber.Necks.RadiusControl
import RicciFlow.CheegerJiangNaber.Entropy.RadiusTruncation

/-! Measurable actual radii and the exact dyadic truncation scale identities. -/

noncomputable section
open MeasureTheory
open scoped NNReal
namespace CheegerJiangNaber.NeckGeometry
open Set Metric
variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  {n k : ℕ} {δ : ℝ≥0} {η : ℝ} {p : X}

/-- Extend the actual center radius by zero off the center set. This is a
measurable extension, not an assertion of ambient continuity or Lipschitzness. -/
def extendedRadius (N : NeckGeometry n k δ η p) (x : X) : ℝ≥0 := by
  classical
  exact if h : x ∈ N.centers then N.radius ⟨x, h⟩ else 0

@[simp] theorem extendedRadius_center (N : NeckGeometry n k δ η p) (x : N.centers) :
    N.extendedRadius (x : X) = N.radius x := by
  simp only [extendedRadius, x.property, dite_eq_left]

@[simp] theorem extendedRadius_eq_zero_of_not_mem (N : NeckGeometry n k δ η p)
    {x : X} (hx : x ∉ N.centers) : N.extendedRadius x = 0 := by
  simp [extendedRadius, hx]

theorem measurable_extendedRadius (N : NeckGeometry n k δ η p) :
    Measurable N.extendedRadius := by
  classical
  exact N.continuous_radius.measurable.dite measurable_const N.measurable_centers

/-- On an admissible ball and for delta<=1/4, every center's time cutoff
lies below the lower endpoint of the dyadic entropy window. -/
theorem radius_cutoff_le_of_near_admissible (N : NeckGeometry n k δ η p)
    (hδ : δ ≤ 1 / 4) (x y : N.centers) {s : ℝ}
    (hxs : (N.radius x : ℝ) ≤ s) (hxy : dist (x : X) (y : X) ≤ s) :
    (N.radius y : ℝ) ^ 2 / 4 ≤ s ^ 2 / 2 := by
  have hs : 0 ≤ s := (N.radius x).coe_nonneg.trans hxs
  have hδR : (δ : ℝ) ≤ 1 / 4 := by exact_mod_cast hδ
  have hm := mul_le_mul hδR hxy (dist_nonneg : 0 ≤ dist (x : X) (y : X))
    (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hh := N.radius_le_add_mul_dist x y
  have hy : (N.radius y : ℝ) ≤ 5 / 4 * s := by nlinarith
  have hsq := (sq_le_sq₀ (N.radius y).coe_nonneg (by positivity : 0 ≤ 5 / 4 * s)).mpr hy
  nlinarith [sq_nonneg s]

/-- Far below the center radius, Lipschitz control puts the entire dyadic
window below every nearby center's cutoff. This is the atomic-scale vanishing
mechanism; it uses no all-small-scales packing estimate. -/
theorem twice_square_le_radius_cutoff_of_below_floor (N : NeckGeometry n k δ η p)
    (hδ : δ ≤ 1) (x y : N.centers) {s : ℝ} (hs : 0 ≤ s)
    (hxs : 4 * s ≤ (N.radius x : ℝ)) (hxy : dist (x : X) (y : X) ≤ s) :
    2 * s ^ 2 ≤ (N.radius y : ℝ) ^ 2 / 4 := by
  have hδR : (δ : ℝ) ≤ 1 := by exact_mod_cast hδ
  have hm := mul_le_mul hδR hxy (dist_nonneg : 0 ≤ dist (x : X) (y : X)) zero_le_one
  have hh := N.radius_le_add_mul_dist y x
  rw [dist_comm (y : X) (x : X)] at hh
  have hy : 3 * s ≤ (N.radius y : ℝ) := by nlinarith
  have hsq := (sq_le_sq₀ (by positivity : 0 ≤ 3 * s) (N.radius y).coe_nonneg).mpr hy
  nlinarith [sq_nonneg s]

/-- Truncating the actual radius leaves an admissible dyadic entropy
window unchanged at every center in the tested ball. -/
theorem truncated_difference_eq_of_near_admissible (N : NeckGeometry n k δ η p)
    (W : ℝ → X → ℝ) (hδ : δ ≤ 1 / 4) (x y : N.centers) {s : ℝ}
    (hxs : (N.radius x : ℝ) ≤ s) (hxy : dist (x : X) (y : X) ≤ s) :
    |radiusTruncatedFunction W N.extendedRadius (s ^ 2 / 2) (y : X) -
      radiusTruncatedFunction W N.extendedRadius (2 * s ^ 2) (y : X)| =
      |W (s ^ 2 / 2) (y : X) - W (2 * s ^ 2) (y : X)| := by
  apply radiusTruncatedFunction_dyadic_difference_eq
  simpa only [N.extendedRadius_center] using N.radius_cutoff_le_of_near_admissible hδ x y hxs hxy

/-- A truncated dyadic difference vanishes below one quarter of the
observed center radius, even though S3 is unavailable at those scales. -/
theorem truncated_difference_eq_zero_of_below_floor (N : NeckGeometry n k δ η p)
    (W : ℝ → X → ℝ) (hδ : δ ≤ 1) (x y : N.centers) {s : ℝ} (hs : 0 ≤ s)
    (hxs : 4 * s ≤ (N.radius x : ℝ)) (hxy : dist (x : X) (y : X) ≤ s) :
    |radiusTruncatedFunction W N.extendedRadius (s ^ 2 / 2) (y : X) -
      radiusTruncatedFunction W N.extendedRadius (2 * s ^ 2) (y : X)| = 0 := by
  apply radiusTruncatedFunction_dyadic_difference_eq_zero
  simpa only [N.extendedRadius_center] using
    N.twice_square_le_radius_cutoff_of_below_floor hδ x y hs hxs hxy

end CheegerJiangNaber.NeckGeometry
