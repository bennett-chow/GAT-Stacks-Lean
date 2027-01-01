/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelRegularity
/-!
# KernelForwardContinuity

Weak continuity with fixed earlier time and variable later pole, including the initial Dirac
value. Conditional on the same supplied K and hK.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle

namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The same conjugate probability viewed with a fixed earlier time and varying
later pole. Off-domain Dirac values merely totalize this family. -/
def forwardKernelProbabilityFamily (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) {a b s : ℝ} (hK : IsEvolvingHeatKernel g a b K)
    (has : a ≤ s) (p : ℝ × M) : ProbabilityMeasure M :=
  if hp : p.1 ∈ Icc s b then conjugateKernelProbability g K hK has hp.1 hp.2 p.2
  else (⟨Measure.dirac p.2, inferInstance⟩ : ProbabilityMeasure M)

theorem coe_forwardKernelProbabilityFamily
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (p : ℝ × M)
    (hp : p.1 ∈ Icc s b) :
    (forwardKernelProbabilityFamily g K hK has p : Measure M) =
      conjugateKernelMeasure g K p.1 p.2 s := by
  have he : forwardKernelProbabilityFamily g K hK has p =
      conjugateKernelProbability g K hK has hp.1 hp.2 p.2 := by
    exact dite_eq_left hp
  exact congrArg ProbabilityMeasure.toMeasure he

theorem forwardKernelProbabilityFamily_self
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hsb : s ≤ b) (x : M) :
    forwardKernelProbabilityFamily g K hK has (s,x) = ⟨Measure.dirac x, inferInstance⟩ := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [coe_forwardKernelProbabilityFamily hK has (s,x) ⟨le_rfl,hsb⟩,
    conjugateKernelMeasure_self]
  rfl

theorem IsEvolvingHeatKernel.continuousOn_forwardKernelProbabilityFamily
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hsb : s < b) :
    ContinuousOn (forwardKernelProbabilityFamily g K hK has) (Icc s b ×ˢ univ) := by
  intro p hp
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro φ
  rw [coe_forwardKernelProbabilityFamily hK has p hp.1,
    ← hK.kernelEvolution_eq_integral has hp.1.1 hp.1.2]
  have h := (hK.solvesContinuousData s ⟨has,hsb⟩ φ φ.continuous).continuous p hp
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with q hq
  rw [coe_forwardKernelProbabilityFamily hK has q hq.1,
    ← hK.kernelEvolution_eq_integral has hq.1.1 hq.1.2]
  rfl
end RicciFlow.Analysis.Heat.Evolving
