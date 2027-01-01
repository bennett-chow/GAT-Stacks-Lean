/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.HarmonicExteriorDistribution
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.LaplacianVariationOscillation

/-! Quantitative variation bounds for actual harmonic differential wedges. -/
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
/-- The actual local harmonic wedge has a native signed Laplacian measure with
variation controlled by original oscillation or Gram/Hessian errors. Rank loss
is retained, and the negative and singular parts are controlled canonically. -/
theorem exists_signed_measure_harmonic_exterior_variation_le_oscillation
    (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ)
    (hu : ∀ a, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u a)) {U : Set M} (hU : IsOpen U)
    (hharm : ∀ a, ∀ x ∈ U, laplacian (LeviCivita g) g (u a) x = 0)
    {L κ : ℝ} (hL0 : 0 ≤ L) (hκ : 0 ≤ κ)
    (hL : ∀ x ∈ U, ∀ a,
      Real.sqrt (g.inner x (gradFun g (u a) x) (gradFun g (u a) x)) ≤ L)
    (hRic : ricciBoundedBelowOn g U (-κ))
    (η : C^∞⟮I, M; ℝ⟯) {K : Set M} (hK : IsCompact K)
    (hηK : tsupport (η : M → ℝ) ⊆ K)
    (hηU : tsupport (η : M → ℝ) ⊆ U) (hη0 : ∀ x, 0 ≤ η x)
    (hη1 : ∀ x, η x ≤ 1) {D : ℝ} (hΔ : ∀ x ∈ K, |ΔG g η x| ≤ D) (c : ℝ) :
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
        (D * (∫ x in K, |q x - c| ∂riemannianVolumeMeasure I M g) +
          2 * ∫ x in K, b x ∂riemannianVolumeMeasure I M g) ∧
      ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
        (∫ᵛ x, φ x ∂<•σ) =
          ∫ x, q x * ΔG g (η * φ) x ∂riemannianVolumeMeasure I M g := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let q : M → ℝ := fun x =>
    letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
    letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
    ‖exteriorPower.ιMulti ℝ k (show Fin k → TangentSpace I x →L[ℝ] ℝ from
      fun a => mfderiv I 𝓘(ℝ, ℝ) (u a) x)‖
  have hq0 (x : M) : 0 ≤ q x := by
    let : NormedSpace ℝ (TangentSpace I x) := inferInstance
    let : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
    exact norm_nonneg _
  have he : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => q x ^ 2) :=
    contMDiffOn_univ.mp (contMDiffOn_norm_exterior_mfderiv_sq g u isOpen_univ
      (fun a => (hu a).contMDiffOn))
  have hqsqrt : (fun x => Real.sqrt (q x ^ 2)) = q :=
    funext fun x => Real.sqrt_sq (hq0 x)
  have hqc : Continuous q := by rw [← hqsqrt]; exact he.continuous.sqrt
  have hH (a : Fin k) : Continuous (fun x => normSq0S g x 2 (hessTensorAt g (u a) x)) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact continuousAt_normSq_hessTensorAt_of_contMDiffOn g isOpen_univ
      (hu a).contMDiffOn (mem_univ x)
  let b := fun x => (k : ℝ) * κ * q x +
    L ^ (k - 2) * (k : ℝ) * ∑ a, normSq0S g x 2 (hessTensorAt g (u a) x)
  have hb : Continuous b := (continuous_const.mul hqc).add
    (continuous_const.mul (continuous_finsetSum _ (fun a _ => hH a)))
  have hb0 (x : M) : 0 ≤ b x := add_nonneg
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hκ) (hq0 x))
    (mul_nonneg (mul_nonneg (pow_nonneg hL0 _) (Nat.cast_nonneg k))
      (Finset.sum_nonneg (fun a _ => normSq0S_nonneg g x 2 _)))
  exact exists_signed_measure_laplacian_variation_le_oscillation g hqc hb hb0
    (neg_harmonic_exterior_norm_isLaplacianLEDistributionalOn g u hu hU hharm hL0 hκ hL hRic)
    η hK hηK hηU hη0 hη1 hΔ c
end DifferentialGeometry
