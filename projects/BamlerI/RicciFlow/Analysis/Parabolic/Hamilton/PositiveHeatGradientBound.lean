/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Hamilton.HeatGradientBound
import RicciFlow.Geometry.Flow.RicciFlow.HamiltonGeometry

/-! # Complete forward Ricci-flow Hamilton estimate from actual curvature bounds -/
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

/-- Positive-time smoothness suffices for a global quadratic-amplitude
heat-gradient bound. The initial face may have only continuous data. -/
theorem forward_heat_gradient_square_bound_positive_time
    (g : ℝ → SmoothRiemannianMetric I M) {a b T B A : ℝ}
    (hT : b - a ≤ T) (hn : 2 ≤ Module.finrank ℝ E) (hB : 0 ≤ B)
    (hflow : IsRicciFlowOn g (Icc a b))
    (hc : ∀ t ∈ Icc a b, RiemannianMetricComplete (g t))
    (hRm : ∀ t ∈ Icc a b, ∀ x, curvDerivNorm 0 (g t) x ≤ B)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (Ioc a b ×ˢ univ))
    (hpos : ∀ t ∈ Ioc a b, ∀ x, 0 ≤ u t x)
    (hA : ∀ t ∈ Ioc a b, ∀ x, u t x ≤ A)
    (hheat : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun r => u r x)
      (laplacian (metricCov (g t)) (g t) (u t) x) t) :
    ∀ t ∈ Ioc a b, ∀ x,
      (t - a) * (g t).inner x (gradientFun (g t) (u t) x)
        (gradientFun (g t) (u t) x) ≤ 2 * Real.exp T * A ^ 2 := by
  intro t ht x
  let c := (a + t) / 2
  have hac : a < c := by dsimp [c]; linarith [ht.1]
  have hct : c < t := by dsimp [c]; linarith [ht.1]
  have hcb : c < b := hct.trans_le ht.2
  have hsub : Icc c b ⊆ Icc a b := fun r hr => ⟨hac.le.trans hr.1, hr.2⟩
  have hsub' : Icc c b ⊆ Ioc a b := fun r hr => ⟨hac.trans_le hr.1, hr.2⟩
  have hh := forward_heat_gradient_square_bound g hcb (show b - c ≤ T by linarith)
    hn hB (hflow.mono hsub) (fun r hr => hc r (hsub hr))
    (fun r hr => hRm r (hsub hr)) u (hu.mono (Set.prod_mono hsub' Subset.rfl))
    (fun r hr => hpos r (hsub' hr)) (fun r hr => hA r (hsub' hr))
    (fun r hr => hheat r ⟨hac.trans hr.1, hr.2⟩) t ⟨hct, ht.2⟩ x
  dsimp only [c] at hh
  nlinarith only [hh]

end RicciFlow.Analysis.Parabolic
