/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RicciFlowOn
import RicciFlow.Geometry.Metric.WassersteinOne

/-! # Actual original-kernel transport in the Ricci metric flow -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory MeasureTheory.ProbabilityMeasure DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal NNReal
universe u
namespace Bamler.SmoothFlow
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {J : Set ℝ}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual original metric-flow rows have the original Riemannian Wasserstein distance. -/
theorem metricFlowOfRicciFlowOn_kernel_wassersteinOne_eq
    (hJ : OrdConnected J) (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K)
    {a b : ℝ} (hab : a < b) (hslab : Icc a b ⊆ J)
    (s t v : J) (has : a ≤ s) (hst : s ≤ t) (hsv : s ≤ v)
    (htb : (t : ℝ) ≤ b) (hvb : (v : ℝ) ≤ b) (p q : M) :
    let F := metricFlowOfRicciFlowOn hJ hflow hK
    wassersteinOnePrimal (F.kernelProbability s t hst p) (F.kernelProbability s v hsv q) =
      riemannianWassersteinOne (g s)
        (conjugateKernelProbability g K (hK a b hab hslab) has hst htb p)
        (conjugateKernelProbability g K (hK a b hab hslab) has hsv hvb q) := by
  dsimp only
  have heq (w : J) (hsw : s ≤ w) (hwb : (w : ℝ) ≤ b) (x : M) :
      (metricFlowOfRicciFlowOn hJ hflow hK).kernelProbability s w hsw x =
        conjugateKernelProbability g K (hK a b hab hslab) has hsw hwb x := by
    apply Subtype.ext
    exact metricFlowOfRicciFlowOn_kernel hJ hflow hK hsw x
  rw [wassersteinOnePrimal_eq_wassersteinOne, heq t hst htb, heq v hsv hvb]
  rfl
end Bamler.SmoothFlow
