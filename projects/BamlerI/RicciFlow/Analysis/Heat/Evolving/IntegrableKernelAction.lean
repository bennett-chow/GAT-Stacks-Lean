/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ClassicalKernelCompletion
import Mathlib.Geometry.Manifold.Metrizable

/-! # Actual kernel action on integrable data is continuous at positive time -/
noncomputable section
open Manifold MeasureTheory Set DifferentialGeometry Filter
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every integrable initial datum gives a continuous actual kernel integral at
a positive time gap. Compactness bounds the original kernel, not a replacement
operator; neither a mass law nor positivity is needed for this conclusion. -/
theorem continuous_kernelEvolution_of_integrable
    {g : ℝ → SmoothRiemannianMetric I M} {a b s t : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hs : a ≤ s) (hst : s < t) (ht : t ≤ b)
    {φ : M → ℝ} (hφ : Integrable φ (sliceVolume g s)) :
    Continuous (kernelEvolution g K s φ t) := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  have hc := hK.classicalCore.continuousPoles s t hs hst ht
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hcont : Continuous (fun x => ∫ y, K x t y s * φ y ∂sliceVolume g s) := by
    apply continuous_of_dominated
      (fun x => ((hc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable.mul
        hφ.aestronglyMeasurable))
      (fun x => Eventually.of_forall fun y => ?_) (hφ.norm.const_mul C)
      (Eventually.of_forall fun y =>
        (hc.comp (continuous_const.prodMk continuous_id)).mul continuous_const)
    change ‖K x t y s * φ y‖ ≤ C * ‖φ y‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC (y, x) (mem_univ _)) (norm_nonneg _)
  change Continuous (fun x => kernelEvolution g K s φ t x)
  simpa only [kernelEvolution, ite_eq_right hst.ne'] using hcont

end RicciFlow.Analysis.Heat.Evolving
