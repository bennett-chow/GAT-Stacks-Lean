/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.CompactEnergy

/-! # Continuous weights on compact locally Lipschitz gradient energy -/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Sobolev
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every continuous signed weight is integrable against the actual gradient
energy of a compact locally Lipschitz function. No global bound on the weight
or finite ambient volume is assumed. -/
theorem integrable_weighted_gradient_energy_of_chart_locallyLipschitz
    (g : SmoothRiemannianMetric I M) {f w : M → ℝ}
    (hf : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target
      (f ∘ (extChartAt I α).symm)) (hc : HasCompactSupport f) (hw : Continuous w) :
    Integrable (fun x => w x * g.inner x (gradientFun g f x) (gradientFun g f x))
      (riemannianVolumeMeasure I M g) := by
  have hi := integrable_gradient_energy_of_chart_locallyLipschitz g hf hc
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hw.continuousOn
  apply (hi.const_mul (max C 0)).mono' (hw.aestronglyMeasurable.mul hi.aestronglyMeasurable)
  apply Eventually.of_forall
  intro x
  dsimp only [Pi.mul_apply]
  by_cases hx : x ∈ tsupport f
  · rw [norm_mul, Real.norm_of_nonneg (metric_inner_self_nonneg g x _)]
    exact mul_le_mul_of_nonneg_right ((hC x hx).trans (le_max_left _ _))
      (metric_inner_self_nonneg g x _)
  · rw [RicciFlow.Geometry.Operator.gradientFun_eq_zero_of_notMem_tsupport g hx]
    simp

end RicciFlow.Analysis.Sobolev
