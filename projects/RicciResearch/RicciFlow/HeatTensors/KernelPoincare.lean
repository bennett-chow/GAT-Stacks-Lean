/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.HeatTensors.KernelWeight
import RicciFlow.Analysis.Heat.Evolving.Poincare

/-!
# Poincaré coercivity for the heat-kernel weight

The weighted measure in the elliptic equation is the same conjugate probability
appearing in heat-energy dissipation. Its Poincaré constant is at most `2 * (t-s)`
under the super-Ricci inequality, hence in particular under Ricci flow.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator

namespace RicciFlow.HeatTensors

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Sharp weighted Poincaré for smooth functions of zero heat-kernel mean. -/
theorem kernel_weighted_poincare
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hSR : ∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun r => (g r).inner y V V) q)
    (x : M) (u : C^∞⟮I, M; ℝ⟯)
    (hu : (∫ y, u y ∂weightedVolume (g s) (kernelLogWeight hK has hst htb x)) = 0) :
    (∫ y, (u y) ^ 2 ∂weightedVolume (g s) (kernelLogWeight hK has hst htb x)) ≤
      2 * (t-s) * ∫ y, (g s).inner y (gradFun (g s) u y) (gradFun (g s) u y)
        ∂weightedVolume (g s) (kernelLogWeight hK has hst htb x) := by
  rw [weightedVolume_kernelLogWeight] at hu ⊢
  have h := (kernelEvolution_two_poincare hK hg has hst htb u u.contMDiff hSR x).2
  rw [ProbabilityTheory.variance_eq_integral u.contMDiff.continuous.measurable.aemeasurable,
    hu] at h
  simpa only [sub_zero, DifferentialGeometry.Geometry.Connection.gradient_eq_gradFun] using h

end RicciFlow.HeatTensors
