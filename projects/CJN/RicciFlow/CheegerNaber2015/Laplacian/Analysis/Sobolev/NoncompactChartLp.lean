/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Analysis.Integration.Measure.LocalRestriction
import DifferentialGeometry.Analysis.Sobolev.Chart.SmoothDensity.Defs

/-! Actual Lp functions restrict to relatively compact coordinate domains. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
open DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "V" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- Canonical chart restriction transfers actual scalar Lp membership on each
relatively compact coordinate domain, without a compact ambient manifold. -/
theorem memLp_chartPushedRaw_of_local_compact
    (g : SmoothRiemannianMetric I M) (a : M) {Ω : Set V}
    (hΩ : MeasurableSet Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ Chart.chartTargetEuclid (I := I) a)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : M → ℝ}
    (hf : MemLp f p (riemannianVolumeMeasure I M g)) :
    MemLp (Chart.chartPushedRaw I a f) p (volume.restrict Ω) := by
  let U := chartRestrictionLp g a hΩ hΩc hΩs p (hf.toLp f)
  apply (Lp.memLp U).ae_eq
  have h₁ := chartRestrictionLp_coeFn g a hΩ hΩc hΩs p (hf.toLp f)
  have h₂ := ae_chartInverse_of_ae g a hΩ hΩc hΩs (MemLp.coeFn_toLp hf)
  filter_upwards [h₁, h₂, ae_restrict_mem hΩ] with y hy₁ hy₂ hyΩ
  rw [hy₁, hy₂, Chart.chartPushedRaw_apply_of_mem a f (hΩs (subset_closure hyΩ))]
end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
