/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelMeasure
/-! # Interval preservation by a supplied evolving heat kernel

The same actual probability measure preserves lower and upper bounds on
continuous initial data, including equal time. No existence theorem is used.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter Manifold MeasureTheory ProbabilityTheory
open scoped ContDiff Topology Manifold BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Simultaneous lower and upper probability bounds propagate through the actual kernel. -/
theorem IsEvolvingHeatKernel.kernelEvolution_mem_Icc_of_bounds
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t L U : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    {h : M → ℝ} (hh : Continuous h) (hbound : ∀ y, h y ∈ Icc L U) (x : M) :
    kernelEvolution g K s h t x ∈ Icc L U := by
  let μ := conjugateKernelMeasure g K t x s
  let := hK.isProbabilityMeasure_conjugate has hst htb x
  have hint : Integrable h μ :=
    hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hK.kernelEvolution_eq_integral has hst htb x]
  constructor
  · calc L = ∫ y, L ∂μ := by simp
         _ ≤ ∫ y, h y ∂μ := integral_mono (integrable_const L) hint (fun y => (hbound y).1)
  · calc (∫ y, h y ∂μ) ≤ ∫ y, U ∂μ :=
           integral_mono hint (integrable_const U) (fun y => (hbound y).2)
         _ = U := by simp
end RicciFlow.Analysis.Heat.Evolving
