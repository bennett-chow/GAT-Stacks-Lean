/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.HarmonicExteriorVariationEnergy
import CheegerColdingNaber.Geometry.Metric.GradientGramDetIntegral
import CheegerColdingNaber.Analysis.SpecialFunctions.PowerOscillation

/-! Actual wedge variation from the original gradient Gram-entry and Hessian errors. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology BigOperators ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Integral.Measure Integral.DivergenceTheorem Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A constant independent of the metric and maps converts original Gram-entry
errors into an actual signed-wedge variation bound, including rank loss. -/
theorem exists_nonneg_harmonic_exterior_variation_bound_of_gram_entries
    (k : ℕ) {L : ℝ} (hL0 : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : SmoothRiemannianMetric I M) (u : Fin k → M → ℝ)
    {U : Set M} (_ : IsOpen U) (_ : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) U)
    (_ : ∀ a, ∀ x ∈ U, laplacian (LeviCivita g) g (u a) x = 0)
    {κ : ℝ} (_ : 0 ≤ κ)
    (_ : ∀ x ∈ U, ∀ a,
      Real.sqrt (g.inner x (gradFun g (u a) x) (gradFun g (u a) x)) ≤ L)
    (_ : ricciBoundedBelowOn g U (-κ))
    (η : C^∞⟮I, M; ℝ⟯) {K : Set M} (_ : IsCompact K) (_ : K ⊆ U)
    (_ : tsupport (η : M → ℝ) ⊆ K) (_ : ∀ x, 0 ≤ η x)
    (_ : ∀ x, η x ≤ 1) {D ε τ : ℝ} (_ : ∀ x ∈ K, |ΔG g η x| ≤ D)
    (_ : (∑ a : Fin k, ∑ b : Fin k, ∫ x in K,
      |g.inner x (gradFun g (u a) x) (gradFun g (u b) x) - if a = b then 1 else 0|
        ∂riemannianVolumeMeasure I M g) ≤ ε * (riemannianVolumeMeasure I M g).real K)
    (_ : (∫ x in K, ∑ a, normSq0S g x 2 (hessTensorAt g (u a) x)
      ∂riemannianVolumeMeasure I M g) ≤ τ * (riemannianVolumeMeasure I M g).real K),
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let q : M → ℝ := fun x =>
      letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
      letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
      ‖exteriorPower.ιMulti ℝ k (show Fin k → TangentSpace I x →L[ℝ] ℝ from
        fun a => mfderiv I 𝓘(ℝ, ℝ) (u a) x)‖;
    let b := fun x => (k : ℝ) * κ * q x +
      L ^ (k - 2) * (k : ℝ) * ∑ a, normSq0S g x 2 (hessTensorAt g (u a) x);
    ∃ σ : SignedMeasure M, IsFiniteMeasure σ.variation ∧
      σ.variation (tsupport (η : M → ℝ))ᶜ = 0 ∧
      σ.toJordanDecomposition.negPart ≤ (riemannianVolumeMeasure I M g).withDensity
        (fun x => ENNReal.ofReal (b x * η x)) ∧
      (∀ A : Set M, 0 ≤ σ.singularPart (riemannianVolumeMeasure I M g) A) ∧
      σ.variation univ ≤ ENNReal.ofReal
        ((D * (C * ε) + 2 * (k : ℝ) * κ * (1 + C * ε) +
          2 * L ^ (k - 2) * (k : ℝ) * τ) * (riemannianVolumeMeasure I M g).real K) ∧
      ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
        (∫ᵛ x, φ x ∂<•σ) =
          ∫ x, q x * ΔG g (η * φ) x ∂riemannianVolumeMeasure I M g := by
  obtain ⟨C, hC, hdet⟩ := exists_nonneg_integral_gradient_gram_det_error_le_entries
    (I := I) (M := M) k hL0
  refine ⟨C, hC, ?_⟩
  intro g u U hU hu hharm κ hκ hL hRic η K hK hKU hηK hη0 hη1 D ε τ hΔ hentries hhess
  have hgram : (∫ x in K, |Matrix.det (Matrix.of fun a b : Fin k =>
      g.inner x (gradFun g (u a) x) (gradFun g (u b) x)) - 1|
      ∂riemannianVolumeMeasure I M g) ≤
      (C * ε) * (riemannianVolumeMeasure I M g).real K := by
    calc
      _ ≤ C * ∑ a, ∑ b, ∫ x in K,
          |g.inner x (gradFun g (u a) x) (gradFun g (u b) x) - if a = b then 1 else 0|
          ∂riemannianVolumeMeasure I M g :=
        hdet g u hU hu hK hKU (fun x hx => hL x (hKU hx))
      _ ≤ C * (ε * (riemannianVolumeMeasure I M g).real K) :=
        mul_le_mul_of_nonneg_left hentries hC
      _ = _ := by ring
  exact exists_local_signed_measure_harmonic_exterior_variation_le_gram_hessian
    g u hU hu hharm hL0 hκ hL hRic η hK hKU hηK hη0 hη1 hΔ hgram hhess
end DifferentialGeometry
