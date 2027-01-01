/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.HarmonicExteriorVariationEnergy
import CheegerColdingNaber.Analysis.SpecialFunctions.PowerOscillation

/-! Normalized variation of actual harmonic wedges using only relative volume. -/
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
/-- A supplied cutoff and relative volume ratio give normalized variation control.
The same native signed measure represents the original Laplacian on the inner set. -/
theorem exists_local_signed_measure_harmonic_exterior_normalized_variation_le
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
    {A : Set M} (hA : 0 < (riemannianVolumeMeasure I M g).real A)
    (hηone : EqOn (η : M → ℝ) (fun _ => 1) A)
    {V : ℝ} (hvol : (riemannianVolumeMeasure I M g).real K ≤
      V * (riemannianVolumeMeasure I M g).real A)
    (hD : 0 ≤ D) (hε : 0 ≤ ε) (hτ : 0 ≤ τ) :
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
      (σ.variation univ).toReal / (riemannianVolumeMeasure I M g).real A ≤
        V * (D * ε + 2 * (k : ℝ) * κ * (1 + ε) +
          2 * L ^ (k - 2) * (k : ℝ) * τ) ∧
      (∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
        (∫ᵛ x, φ x ∂<•σ) =
          ∫ x, q x * ΔG g (η * φ) x ∂riemannianVolumeMeasure I M g) ∧
      ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
        tsupport (φ : M → ℝ) ⊆ A →
        (∫ᵛ x, φ x ∂<•σ) = ∫ x, q x * ΔG g φ x ∂riemannianVolumeMeasure I M g := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let μ := riemannianVolumeMeasure I M g
  obtain ⟨σ, hσf, hσs, hσneg, hσsing, hσmass, hσ⟩ :=
    exists_local_signed_measure_harmonic_exterior_variation_le_gram_hessian
      g u hU hu hharm hL0 hκ hL hRic η hK hKU hηK hη0 hη1 hΔ hgram hhess
  refine ⟨σ, hσf, hσs, hσneg, hσsing, ?_, hσ, ?_⟩
  · let C := D * ε + 2 * (k : ℝ) * κ * (1 + ε) +
      2 * L ^ (k - 2) * (k : ℝ) * τ
    have hC : 0 ≤ C := by dsimp only [C]; positivity
    have hmass := ENNReal.toReal_mono ENNReal.ofReal_ne_top hσmass
    change (σ.variation univ).toReal ≤ (ENNReal.ofReal (C * μ.real K)).toReal at hmass
    rw [ENNReal.toReal_ofReal (mul_nonneg hC measureReal_nonneg)] at hmass
    change (σ.variation univ).toReal / μ.real A ≤ V * C
    apply (div_le_iff₀ hA).mpr
    calc
      _ ≤ C * μ.real K := hmass
      _ ≤ C * (V * μ.real A) := mul_le_mul_of_nonneg_left hvol hC
      _ = _ := by ring
  · intro φ hφ hs
    have hprod : η * φ = φ := by
      ext x
      change η x * φ x = φ x
      by_cases hx : x ∈ A
      · rw [hηone hx, one_mul]
      · have hz : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))
        simp only [hz, mul_zero]
    simpa only [hprod] using hσ φ hφ
end DifferentialGeometry
