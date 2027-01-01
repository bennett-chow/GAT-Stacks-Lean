/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.Geometry

/-! Control of actual neck radii when the center changes. -/

noncomputable section
open Set Metric MeasureTheory
open scoped NNReal
namespace CheegerJiangNaber.NeckGeometry
variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  {n k : ℕ} {δ : ℝ≥0} {η : ℝ} {p : X}

/-- The actual neck radius changes by at most its specified Lipschitz budget. -/
theorem radius_le_add_mul_dist (N : NeckGeometry n k δ η p) (x y : N.centers) :
    (N.radius y : ℝ) ≤ (N.radius x : ℝ) + (δ : ℝ) * dist (x : X) (y : X) := by
  have hh := N.lipschitz_radius.dist_le_mul y x
  have hd : (N.radius y : ℝ) - N.radius x ≤ (δ : ℝ) * dist (x : X) (y : X) := by
    apply (le_abs_self _).trans
    simpa only [NNReal.dist_eq, Subtype.dist_eq, dist_comm (y : X) (x : X)] using hh
  linarith

/-- A center within one tested radius has initial radius at most twice that
radius. This justifies the larger comparison scale in ellipsoid descent. -/
theorem radius_le_twice_of_near_center (N : NeckGeometry n k δ η p) (hδ : δ ≤ 1)
    (x y : N.centers) {S : ℝ} (hxr : (N.radius x : ℝ) ≤ S)
    (hxy : dist (x : X) (y : X) ≤ S) : (N.radius y : ℝ) ≤ 2 * S := by
  have hδR : (δ : ℝ) ≤ 1 := by exact_mod_cast hδ
  have hd := mul_le_mul hδR hxy (dist_nonneg : 0 ≤ dist (x : X) (y : X)) zero_le_one
  have hr := N.radius_le_add_mul_dist x y
  nlinarith

end CheegerJiangNaber.NeckGeometry
