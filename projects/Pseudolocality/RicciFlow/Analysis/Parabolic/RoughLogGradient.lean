/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Hamilton.ForwardRicciFlow
import RicciFlow.Analysis.Parabolic.Hamilton.ConjugateRicciFlow

/-! # Original rough logarithmic gradient contracts in both orientations -/
set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry.Flow
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]


/-- The original logarithmic gradient inequality, with its coefficient independent
of the solution and amplitude, valid at every positive value including the top face. -/
theorem rough_log_gradient_forward
    (g : ℝ → SmoothRiemannianMetric I M) {a b T B A : ℝ}
    (hab : a < b) (hT : b - a ≤ T) (hn : 2 ≤ Module.finrank ℝ E) (hB : 0 ≤ B)
    (hflow : IsRicciFlowOn g (Icc a b))
    (hc : ∀ t ∈ Icc a b, RiemannianMetricComplete (g t))
    (hRm : ∀ t ∈ Icc a b, ∀ x, curvDerivNorm 0 (g t) x ≤ B)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (Icc a b ×ˢ univ))
    (hpos : ∀ t ∈ Icc a b, ∀ x, 0 ≤ u t x)
    (hA : ∀ t ∈ Icc a b, ∀ x, u t x ≤ A)
    (hheat : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun r => u r x)
      (laplacian (metricCov (g t)) (g t) (u t) x) t) :
    ∀ t ∈ Ioc a b, ∀ x, 0 < u t x →
      (t - a) * ((g t).inner x (gradientFun (g t) (u t) x)
        (gradientFun (g t) (u t) x) / u t x) ≤
        Real.exp T * (u t x * Real.log (A / u t x) + u t x) := by
  intro t ht x hux
  have hh := forward_ricci_flow_hamilton g hab hT hn hB hflow hc hRm u hu hpos hA hheat t ht x hux
  rw [hamiltonEntropy_eq_log_div (hux.trans_le (hA t ⟨ht.1.le, ht.2⟩ x)) hux] at hh
  exact hh

/-- The original logarithmic gradient inequality, with its coefficient independent
of the solution and amplitude, valid at every positive value including the top face. -/
theorem rough_log_gradient_conjugate
    (g : ℝ → SmoothRiemannianMetric I M) {a b T B₀ B₁ A : ℝ}
    (hab : a < b) (hT : b - a ≤ T) (hn : 2 ≤ Module.finrank ℝ E) (hB₀ : 0 ≤ B₀)
    (hflow : IsRicciFlowOn g (Icc a b))
    (hc : ∀ t ∈ Icc a b, RiemannianMetricComplete (g t))
    (hRm : ∀ t ∈ Icc a b, ∀ x, curvDerivNorm 0 (g t) x ≤ B₀)
    (hDRm : ∀ t ∈ Icc a b, ∀ x, curvDerivNorm 1 (g t) x ≤ B₁)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u)
      (Icc 0 (b - a) ×ˢ univ))
    (hpos : ∀ s ∈ Icc 0 (b - a), ∀ x, 0 ≤ u s x)
    (hA : ∀ s ∈ Icc 0 (b - a), ∀ x, u s x ≤ A)
    (hheat : ∀ s ∈ Ioo 0 (b - a), ∀ x, HasDerivAt (fun r => u r x)
      (laplacian (metricCov (g (b - s))) (g (b - s)) (u s) x -
        metricScalarAt (g (b - s)) x * u s x) s) :
    ∀ s ∈ Ioc 0 (b - a), ∀ x, 0 < u s x →
      s * ((g (b - s)).inner x (gradientFun (g (b - s)) (u s) x)
        (gradientFun (g (b - s)) (u s) x) / u s x) ≤
        conjugateHamiltonConstant (Module.finrank ℝ E) B₀ B₁ T *
          (u s x * Real.log (A / u s x) + u s x) := by
  intro t ht x hux
  have hh := conjugate_ricci_flow_hamilton g hab hT hn hB₀ hflow hc hRm hDRm
    u hu hpos hA hheat t ht x hux
  rw [hamiltonEntropy_eq_log_div (hux.trans_le (hA t ⟨ht.1.le, ht.2⟩ x)) hux] at hh
  exact hh

end RicciFlow.Analysis.Parabolic
