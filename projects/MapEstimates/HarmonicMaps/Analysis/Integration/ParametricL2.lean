/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import HarmonicMaps.Analysis.Integration.ParametricLocalIntegrability
import Mathlib.MeasureTheory.Function.L2Space


/-! # L2 transport on compact parametrization subsets

Local integrability of a function and its squared norm gives actual L2
membership on compact coordinate sets, for the actual metric volume.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable [MeasurableSpace E] [BorelSpace E]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- L2 functions for actual metric volume pull back to L2 on every compact
coordinate subset of an actual smooth parametrization. -/
theorem memLp_two_comp_parametrization_of_isCompact
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : SmoothRiemannianMetric I M)
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M 1)
    {f : M → F} (hf : MemLp f 2 (riemannianVolumeMeasure I M g))
    {K : Set E} (hK : IsCompact K) (hKs : K ⊆ Ψ.source) :
    MemLp (fun z => f (Ψ z)) 2 (volume.restrict K) := by
  borelize E
  have : IsLocallyFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have h1 := locallyIntegrableOn_comp_parametrization g Ψ
    (hf.locallyIntegrable (by norm_num))
  have hsq := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have h2 := locallyIntegrableOn_comp_parametrization g Ψ hsq.locallyIntegrable
  exact (memLp_two_iff_integrable_sq_norm
    (h1.integrableOn_compact_subset hKs hK).aestronglyMeasurable).mpr
      (h2.integrableOn_compact_subset hKs hK)

end DifferentialGeometry.Integral.Measure
end
