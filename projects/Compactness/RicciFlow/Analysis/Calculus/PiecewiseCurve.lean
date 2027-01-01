/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.Derivative.Curve

/-!
# Restriction and continuity for canonical piecewise smooth curves
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Manifold DifferentialGeometry.Analysis.Calculus
open scoped ContDiff Manifold
namespace DifferentialGeometry.Analysis.Calculus.PiecewiseContMDiffOn
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ∞ω} {gamma : ℝ → M} {a b c d : ℝ}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Piecewise smooth curves are continuous on their full closed interval. -/
theorem continuousOn (h : PiecewiseContMDiffOn I n gamma a b) :
    ContinuousOn gamma (Icc a b) := by
  induction h with
  | of_contMDiffOn h => exact h.continuousOn
  | @trans a b c hab hbc _ _ ihab ihbc =>
    rw [← Icc_union_Icc_eq_Icc hab.le hbc.le]
    exact (continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc).mpr ⟨ihab,ihbc⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Restrict a piecewise smooth curve to any closed subinterval, preserving corners. -/
theorem mono_Icc (h : PiecewiseContMDiffOn I n gamma a b)
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    PiecewiseContMDiffOn I n gamma c d := by
  revert c d
  induction h with
  | of_contMDiffOn h =>
    intro c d hac _ hdb
    exact .of_contMDiffOn (h.mono (Icc_subset_Icc hac hdb))
  | @trans a b e hab hbe _ _ ihab ihbe =>
    intro c d hac hcd hde
    by_cases hdb : d ≤ b
    · exact ihab hac hcd hdb
    by_cases hbc : b ≤ c
    · exact ihbe hbc hcd hde
    exact .trans (lt_of_not_ge hbc) (lt_of_not_ge hdb)
      (ihab hac (le_of_lt (lt_of_not_ge hbc)) le_rfl)
      (ihbe le_rfl (le_of_lt (lt_of_not_ge hdb)) hde)

end DifferentialGeometry.Analysis.Calculus.PiecewiseContMDiffOn
