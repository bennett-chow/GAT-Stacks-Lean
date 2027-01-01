/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StrongSplitting
import RicciFlow.Bamler.Structure.SplittingStaticRadiusRestriction

/-! # Retaining actual split/static tests at a smaller selected radius

The smaller radius uses an adjusted tolerance with δ ≤ ε r². The same actual
caloric coordinates, original metric, kernel and physical pole are retained.
The scalar-mean field remains the literal unnormalized printed bound.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

/-- The complete smaller-radius band lies in the original unit band under the explicit budget. -/
theorem splitting_band_subset_of_unit_radius_budget {T δ ε r : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hr : r ∈ Ioc (0 : ℝ) 1) (hbudget : δ ≤ ε * r ^ 2) :
    Icc (splittingStart T ε r) (splittingEnd T ε r) ⊆
      Icc (splittingStart T δ 1) (splittingEnd T δ 1) := by
  have hrsq : r ^ 2 ≤ 1 := by nlinarith only [hr.1, hr.2]
  have hδε : δ ≤ ε := hbudget.trans (mul_le_of_le_one_right hε.le hrsq)
  apply Icc_subset_Icc
  · simp only [splittingStart, one_pow, mul_one]
    apply sub_le_sub_left
    exact (mul_le_of_le_one_right (inv_nonneg.mpr hε.le) hrsq).trans (inv_anti₀ hδ hδε)
  · simpa only [splittingEnd, one_pow, mul_one] using sub_le_sub_left hbudget T

/-- Strong splitting in every signed dimension persists from the unit radius
at the stated explicit budget, by the established general radius restriction. -/
theorem IsStronglySplit.restrict_unit_radius
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {T δ ε r : ℝ} {p : M} {k : ℤ}
    (h : IsStronglySplit g K T δ 1 p k)
    (hδ : 0 < δ) (hr : r ∈ Ioc (0 : ℝ) 1) (hbudget : δ ≤ ε * r ^ 2) :
    IsStronglySplit g K T ε r p k := by
  obtain ⟨y, hy⟩ := h
  exact ⟨y, hy.restrict_radius hδ hr.1 hr.2 (by simpa only [one_pow, mul_one] using hbudget)⟩

end RicciFlow.Bamler.Structure
