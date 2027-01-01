/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Comparison.ReferenceLocalDoubling
import RicciFlow.Geometry.Metric.RicciModelChange

/-! # Actual reference doubling in arbitrary finite-dimensional normed models -/
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open RicciFlow.Geometry.Metric
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Comparison
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual local doubling conclusion holds in the original arbitrary
normed model. A linear identity change preserves the original Ricci tensor,
balls and volume and introduces no replacement norm on the original model. -/
theorem reference_ball_uniform_doubling_real_normed
    (q : SmoothRiemannianMetric I M) (x : M) (hn : 2 ≤ Module.finrank ℝ E)
    {κ H₀ R : ℝ} (hκ : 0 ≤ κ) (hH : 0 ≤ H₀) (hR : 0 < R) (hscale : R ^ 2 ≤ H₀)
    (hRic : ricciBoundedBelowOn q (riemannianBallOf q x R) (-κ)) :
    (riemannianVolumeMeasure I M q).real (riemannianBallOf q x R) ≤
      doublingConstant (Module.finrank ℝ E) (κ * H₀) *
        (riemannianVolumeMeasure I M q).real (riemannianBallOf q x (R / 2)) := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : E ≃L[ℝ] F := (LinearEquiv.ofFinrankEq E F (by simp [F])).toContinuousLinearEquiv
  have hdim : Module.finrank ℝ F = Module.finrank ℝ E := by simp [F]
  let : NeZero (Module.finrank ℝ F) := ⟨by rw [hdim]; omega⟩
  let := boundaryless_modelChange (I := I) e
  let Q := modelChangeMetric e q
  have hball (ρ : ℝ) : riemannianBallOf Q x ρ = riemannianBallOf q x ρ := by
    ext y
    simp only [riemannianBallOf, mem_ofPred_eq, Q, modelChangeMetric_edist]
  have hric : ricciBoundedBelowOn Q (riemannianBallOf Q x R) (-κ) := by
    rw [hball]
    exact modelChangeMetric_ricci_lower e q hRic
  have he := reference_ball_uniform_doubling_real Q x (by rwa [hdim]) hκ hH hR hscale hric
  dsimp only [Q] at he
  rw [modelChangeMetric_volume e q] at he
  rw [hdim] at he
  dsimp only [Q] at hball
  simpa only [hball] using he

end RicciFlow.Geometry.Comparison
