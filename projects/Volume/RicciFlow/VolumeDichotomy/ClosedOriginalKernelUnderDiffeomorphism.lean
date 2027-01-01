/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Analysis.Heat.Evolving.KernelMeasure
import DifferentialGeometry.Geometry.Operator.Laplacian.Pullback
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! # The actual closed conjugate measures on a standard-model copy

Forward heat uniqueness compares the two chosen kernel measures on every
continuous test, including the terminal pole. This allows the same metric-flow
comparison to be used after changing the model of the closed source.
-/

noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.VolumeDichotomy
variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]
  [BoundarylessManifold I M] [BoundarylessManifold J N]

/-- Pulling a classical heat solution back by one time-independent
diffeomorphism preserves its continuous initial data on the closed slab. -/
theorem original_heatSolution_pullback (g : ℝ → SmoothRiemannianMetric J N)
    (Φ : M ≃ₘ⟮I, J⟯ N) {s b : ℝ} {f : N → ℝ} {u : ℝ → N → ℝ}
    (hu : IsHeatSolution g s b f u) :
    IsHeatSolution (fun r => Diffeomorph.pullbackMetricCross (g r) Φ) s b
      (f ∘ Φ) (fun r => u r ∘ Φ) := by
  refine ⟨hu.continuous.comp (continuous_fst.prodMk (Φ.continuous.comp continuous_snd)).continuousOn
    (fun p hp => ⟨hp.1, mem_univ _⟩), ?_, ?_, fun x => hu.initial (Φ x)⟩
  · intro r hr
    exact (hu.spatialC2 r hr).comp (Φ.contMDiff.of_le (by decide))
  · intro r hr x
    change HasDerivAt (fun q => u q (Φ x)) _ r
    simpa only [sliceLaplacian, laplacian_pullbackCross (g r) Φ
      ((hu.spatialC2 r hr).contMDiffAt (x := Φ x))] using hu.equation r hr (Φ x)

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
variable [CompactSpace M] [CompactSpace N]

/-- Pushforward of the entire chosen kernel measure agrees for every pair
of admitted times under a cross-model metric pullback. -/
theorem original_conjugateKernelMeasure_map_diffeomorph
    (g : ℝ → SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N)
    {s t : ℝ} (hst : s ≤ t) {K : KernelFunction N} {K' : KernelFunction M}
    (hK : IsEvolvingHeatKernel g s t K)
    (hK' : IsEvolvingHeatKernel (fun r => Diffeomorph.pullbackMetricCross (g r) Φ) s t K')
    (x : M) :
    (conjugateKernelMeasure (fun r => Diffeomorph.pullbackMetricCross (g r) Φ) K' t x s).map
      (Φ : M → N) = conjugateKernelMeasure g K t (Φ x) s := by
  rcases hst.eq_or_lt with rfl | hst
  · simp [Measure.map_dirac' Φ.continuous.measurable]
  let : TopologicalSpace.MetrizableSpace N := Manifold.metrizableSpace J N
  let : IsProbabilityMeasure (conjugateKernelMeasure g K t (Φ x) s) :=
    hK.isProbabilityMeasure_conjugate le_rfl hst.le le_rfl _
  let : IsProbabilityMeasure
      (conjugateKernelMeasure (fun r => Diffeomorph.pullbackMetricCross (g r) Φ) K' t x s) :=
    hK'.isProbabilityMeasure_conjugate le_rfl hst.le le_rfl _
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map Φ.continuous.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  have u := original_heatSolution_pullback g Φ
    (hK.solvesContinuousData s ⟨le_rfl, hst⟩ f f.continuous)
  have h := hK'.uniqueContinuousData s ⟨le_rfl, hst⟩ (f ∘ Φ)
    (f.continuous.comp Φ.continuous) _ u t ⟨hst.le, le_rfl⟩ x
  simpa only [Function.comp_apply,
    hK.kernelEvolution_eq_integral le_rfl hst.le le_rfl,
    hK'.kernelEvolution_eq_integral le_rfl hst.le le_rfl] using h.symm

end RicciFlow.VolumeDichotomy
