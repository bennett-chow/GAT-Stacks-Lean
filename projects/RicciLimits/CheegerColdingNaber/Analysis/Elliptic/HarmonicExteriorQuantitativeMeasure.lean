/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.HarmonicExteriorVariationEnergy
import CheegerColdingNaber.Analysis.Elliptic.LocalHarmonicExteriorSingularSupport
import CheegerColdingNaber.Analysis.Integration.LocalSignedMeasureExt
import CheegerColdingNaber.Analysis.SpecialFunctions.PowerOscillation

/-! A single actual local harmonic-wedge measure with all quantitative and singular properties. -/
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
/-- The same native signed measure has the original product-test identity,
Gram/Hessian variation bound, controlled negative part and nonnegative singular
part supported on the original zero-set boundary in the inner open region. -/
theorem exists_local_signed_measure_harmonic_exterior_quantitative_properties
    (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ)
    {U : Set M} (hU : IsOpen U) (hu : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) U)
    (hharm : ∀ a, ∀ x ∈ U, laplacian (LeviCivita g) g (u a) x = 0)
    {L κ : ℝ} (hL0 : 0 ≤ L) (hκ : 0 ≤ κ)
    (hL : ∀ x ∈ U, ∀ a,
      Real.sqrt (g.inner x (gradFun g (u a) x) (gradFun g (u a) x)) ≤ L)
    (hRic : ricciBoundedBelowOn g U (-κ))
    (η : C^∞⟮I, M; ℝ⟯) {K : Set M} (hK : IsCompact K) (hKU : K ⊆ U)
    (hηK : tsupport (η : M → ℝ) ⊆ K) (hη0 : ∀ x, 0 ≤ η x)
    (hη1 : ∀ x, η x ≤ 1) {D ε τ : ℝ} (hΔ : ∀ x ∈ K, |ΔG g η x| ≤ D)
    (hgram : (∫ x in K, |Matrix.det (Matrix.of fun a b : Fin k =>
      g.inner x (gradFun g (u a) x) (gradFun g (u b) x)) - 1|
        ∂riemannianVolumeMeasure I M g) ≤ ε * (riemannianVolumeMeasure I M g).real K)
    (hhess : (∫ x in K, ∑ a, normSq0S g x 2 (hessTensorAt g (u a) x)
      ∂riemannianVolumeMeasure I M g) ≤ τ * (riemannianVolumeMeasure I M g).real K)
    {A : Set M} (hA : IsOpen A) (hηone : EqOn (η : M → ℝ) (fun _ => 1) A) :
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
      (σ.singularPart (riemannianVolumeMeasure I M g)).variation
        (A ∩ (frontier {x | q x = 0})ᶜ) = 0 ∧
      σ.variation univ ≤ ENNReal.ofReal
        ((D * ε + 2 * (k : ℝ) * κ * (1 + ε) +
          2 * L ^ (k - 2) * (k : ℝ) * τ) * (riemannianVolumeMeasure I M g).real K) ∧
      ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
        (∫ᵛ x, φ x ∂<•σ) =
          ∫ x, q x * ΔG g (η * φ) x ∂riemannianVolumeMeasure I M g := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨σ, hσf, hσs, hσneg, hσsing, hσmass, hσ⟩ :=
    exists_local_signed_measure_harmonic_exterior_variation_le_gram_hessian
      g u hU hu hharm hL0 hκ hL hRic η hK hKU hηK hη0 hη1 hΔ hgram hhess
  have hηc : HasCompactSupport (η : M → ℝ) :=
    hK.of_isClosed_subset (isClosed_tsupport _) hηK
  obtain ⟨τ, _, _, _, _, hτcritical, _, hτ⟩ :=
    exists_local_signed_measure_harmonic_exterior_with_singular_support
      g u hU hu hharm hL0 hκ hL hRic η hηc (hηK.trans hKU) hη0 hA hηone
  have heq : σ = τ := by
    have hh := signedMeasure_restrict_eq_of_integral_eq_smooth_supported
      (I := I) isOpen_univ (σ := σ) (τ := τ)
      (fun φ hφ _ => (hσ φ hφ).trans (hτ φ hφ).symm)
    simpa only [VectorMeasure.restrict_univ] using hh
  refine ⟨σ, hσf, hσs, hσneg, hσsing, ?_, hσmass, hσ⟩
  simpa only [heq] using hτcritical
end DifferentialGeometry
