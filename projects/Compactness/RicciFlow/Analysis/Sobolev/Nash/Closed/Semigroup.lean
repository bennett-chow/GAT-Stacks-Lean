/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Heat.Semigroup.Defs
import RicciFlow.Analysis.Parabolic.Spectral.EnergyDefect

/-! # Identification of the actual closed heat semigroup -/
noncomputable section
open DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Integral.Measure
namespace RicciFlow.Analysis.Sobolev
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The pinned closed heat operator is exactly the abstract spectral semigroup
for its canonical Laplacian basis, including the defined negative-time values. -/
theorem closed_heat_eq_spectral (g : SmoothRiemannianMetric I M) (t : ℝ) :
    heatSemigroup g t = abstractSpectralSemigroup
      (resolventHilbertEigenbasisSigma g) (fun i => lambda_nonneg i) t := by
  by_cases ht : 0 ≤ t
  · ext u
    rw [heatSemigroup_apply_of_nonneg g ht,
      abstractSpectralSemigroup_apply_of_nonneg _ _ ht]
    rfl
  · rw [heatSemigroup_of_neg g (lt_of_not_ge ht),
      abstractSpectralSemigroup_of_neg _ _ (lt_of_not_ge ht)]
end RicciFlow.Analysis.Sobolev
