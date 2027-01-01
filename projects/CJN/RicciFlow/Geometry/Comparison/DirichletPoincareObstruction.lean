/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Measure.BallProbability
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared

/-! A whole compact ball cannot support a zero-boundary Poincare inequality. -/

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ProbabilityTheory
namespace RicciFlow.Analysis.Elliptic
open DifferentialGeometry Geometry.Operator Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
  [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The constant function one contradicts the printed Dirichlet inequality on
a saturated compact ball. A valid local statement needs a domain condition,
such as the positive-volume exterior anchor used by our Poisson construction. -/
theorem not_dirichlet_poincare_of_ball_eq_univ
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (x : M) {r : ℝ} (hr : 0 < r) (hball : riemannianBallOf g x r = univ) (C : ℝ) :
    ¬ ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      tsupport f ⊆ riemannianBallOf g x r →
      (∫ y, f y ^ 2 ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g x r]) ≤
        C * r ^ 2 * ∫ y, normGradSqFun g f y
          ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g x r] := by
  intro h
  let : IsProbabilityMeasure
      (riemannianVolumeMeasure I M g)[|riemannianBallOf g x r] :=
    isProbabilityMeasure_cond_riemannianBall g hg x hr
  have hs : tsupport (fun _ : M => (1 : ℝ)) ⊆ riemannianBallOf g x r := by
    rw [hball]
    exact subset_univ _
  have h1 := h (fun _ => 1) contMDiff_const (HasCompactSupport.of_compactSpace _) hs
  have hg0 (y : M) : normGradSqFun g (fun _ : M => (1 : ℝ)) y = 0 := by
    simp only [normGradSqFun, gradFun_const, map_zero]
  simp only [hg0] at h1
  norm_num at h1
end RicciFlow.Analysis.Elliptic
