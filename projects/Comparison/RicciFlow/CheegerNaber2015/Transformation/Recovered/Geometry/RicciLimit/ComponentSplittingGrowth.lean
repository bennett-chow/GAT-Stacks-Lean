/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Metric.BallSplittingGrowth
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.RicciLimit.ComponentSplittingRealErrors

/-! Quantitative growth from actual component-splitting normalizations. -/
noncomputable section
namespace DifferentialGeometry
open Bundle Manifold Matrix Finset MeasureTheory Set
open Geometry.Operator Geometry.Connection Geometry.Riemannian.VolumeComparison
open Integral.Measure Tensor0SBundle
open scoped Manifold ContDiff ENNReal ProbabilityTheory Matrix.Norms.Operator
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Actual component-splitting normalizations supply all real integral inputs
of the matrix, gradient, exterior and Hessian growth estimates. -/
theorem componentSplitting_normalization_growth
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (p : M) (hn : 2 ≤ Module.finrank ℝ E) {a R₀ ρ ε : ℝ}
    (ha : 0 ≤ a) (hRρ : R₀ < ρ)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g p R₀) (-a / R₀ ^ 2))
    {k : ℕ} (u : Fin k → M → ℝ)
    (hu : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u i) (riemannianBallOf g p ρ))
    (hε1 : ε ≤ 1)
    (hsmall : (k : ℝ) * (doublingConstant (Module.finrank ℝ E) a * ε) ≤ 1 / 2)
    (A : ℝ → Matrix (Fin k) (Fin k) ℝ) (hA₂ : A 2 = 1)
    (hfamily : ∀ r ∈ Icc (2 : ℝ) R₀, (A r).IsLowerTriangular ∧
      (∀ i, 0 < A r i i) ∧ IsComponentSplittingOnBall g
        (fun i y => ∑ b, A r i b * u b y) p r ε)
    {r : ℝ} (hr : r ∈ Icc (2 : ℝ) R₀) :
    let α := (8 * (k : ℝ) ^ 3 * (1 + (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 2) ^ k)) *
      doublingConstant (Module.finrank ℝ E) a / Real.log 2
    let C := 1 + (2 : ℝ) ^ k + k + ((k : ℝ) + 2) * α
    0 < C ∧ ‖A r‖ ≤ r ^ (C * ε) ∧ ‖(A r)⁻¹‖ ≤ r ^ (C * ε) ∧
      (∀ x ∈ riemannianBallOf g p r, ∀ i,
        Real.sqrt (g.inner x (gradFun g (u i) x) (gradFun g (u i) x)) ≤
          (1 + C * ε) * r ^ (C * ε)) ∧
      (∀ x ∈ riemannianBallOf g p r,
        letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
        letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
        letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
        let du : Fin k → TangentSpace I x →L[ℝ] ℝ := fun i => mfderiv I 𝓘(ℝ, ℝ) (u i) x
        ‖exteriorPower.ιMulti ℝ k du‖ ≤ (1 + C * ε) * r ^ (C * ε)) ∧
      (∀ i, r ^ 2 * (∫ x, normSq0S g x 2 (hessTensorAt g (u i) x)
        ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p r]) ≤
          C * ε * r ^ (C * ε)) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hε : 0 ≤ ε := (hfamily r hr).2.2.tolerance_pos.le
  exact normalization_and_splitting_growth_of_ricci_lower g hg p hn ha hRρ hRic u hu
    hε hε1 hsmall A hA₂
    (fun t ht => (hfamily t ht).1) (fun t ht => (hfamily t ht).2.1)
    (fun t ht i j => ((hfamily t ht).2.2.real_error_bounds.1 i j).2.2)
    (fun t ht x hx j => (hfamily t ht).2.2.gradient j x hx)
    (fun t ht j => ((hfamily t ht).2.2.real_error_bounds.2 j).2) hr
end DifferentialGeometry
