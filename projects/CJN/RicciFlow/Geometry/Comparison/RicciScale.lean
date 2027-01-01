/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Comparison.BonnetMyers.RicciBound

/-! Monotonicity and scale-one consequences of actual Ricci lower bounds. -/

noncomputable section
open Manifold
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Riemannian.BonnetMyers
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Lowering the curvature constant preserves an actual Ricci lower bound. -/
theorem RicciBoundedBelow.mono {g : SmoothRiemannianMetric I M} {a b : ℝ}
    (h : RicciBoundedBelow g a) (hba : b ≤ a) : RicciBoundedBelow g b := by
  intro x v
  exact (mul_le_mul_of_nonneg_right hba (metric_inner_self_nonneg g x v)).trans (h x v)

/-- A curvature scale at most one supplies the unscaled lower bound required
by the fixed-interval coarse splitting argument. -/
theorem ricciBoundedBelow_of_scaled_le_one [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2)) :
    RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1)) := by
  have hn : 1 ≤ Module.finrank ℝ E := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hnR : 0 ≤ (Module.finrank ℝ E : ℝ) - 1 :=
    sub_nonneg.mpr (by exact_mod_cast hn)
  have hk2 : κ ^ 2 ≤ 1 := by nlinarith
  apply hRic.mono
  nlinarith only [mul_nonneg hnR (sub_nonneg.mpr hk2)]

end DifferentialGeometry.Geometry.Riemannian.BonnetMyers
