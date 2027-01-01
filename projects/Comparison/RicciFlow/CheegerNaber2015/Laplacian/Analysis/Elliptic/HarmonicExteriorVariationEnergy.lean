/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.LocalHarmonicExteriorVariationOscillation
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.SpecialFunctions.PowerOscillation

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
theorem exists_local_signed_measure_harmonic_exterior_variation_le_gram_hessian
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
      ∂riemannianVolumeMeasure I M g) ≤ τ * (riemannianVolumeMeasure I M g).real K) :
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
        ((D * ε + 2 * (k : ℝ) * κ * (1 + ε) +
          2 * L ^ (k - 2) * (k : ℝ) * τ) * (riemannianVolumeMeasure I M g).real K) ∧
      ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
        (∫ᵛ x, φ x ∂<•σ) =
          ∫ x, q x * ΔG g (η * φ) x ∂riemannianVolumeMeasure I M g := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let q : M → ℝ := fun x =>
    letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
    letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
    ‖exteriorPower.ιMulti ℝ k (show Fin k → TangentSpace I x →L[ℝ] ℝ from
      fun a => mfderiv I 𝓘(ℝ, ℝ) (u a) x)‖
  classical
  let b := fun x => (k : ℝ) * κ * q x +
    L ^ (k - 2) * (k : ℝ) * ∑ a, normSq0S g x 2 (hessTensorAt g (u a) x)
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  obtain ⟨σ, hσf, hσs, hσneg, hσsing, hσmass, hσ⟩ :=
    exists_local_signed_measure_harmonic_exterior_variation_le_oscillation
      g u hU hu hharm hL0 hκ hL hRic η hK hKU hηK hη0 hη1 hΔ 1
  refine ⟨σ, hσf, hσs, hσneg, hσsing, ?_, hσ⟩
  change σ.variation univ ≤ ENNReal.ofReal
    (D * (∫ x in K, |q x - 1| ∂μ) + 2 * ∫ x in K, b x ∂μ) at hσmass
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simpa only [Measure.restrict_empty, integral_zero_measure, mul_zero, add_zero,
      measureReal_empty] using hσmass
  have hD : 0 ≤ D := (abs_nonneg _).trans (hΔ x₀ hx₀)
  have hq0 (x : M) : 0 ≤ q x := by
    let : NormedSpace ℝ (TangentSpace I x) := inferInstance
    let : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
    exact norm_nonneg _
  have he := contMDiffOn_norm_exterior_mfderiv_sq g u hU hu
  change ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => q x ^ 2) U at he
  have hqc : ContinuousOn q K := by
    have hh := (he.continuousOn.mono hKU).sqrt
    simpa only [Real.sqrt_sq (hq0 _)] using hh
  have hH (a : Fin k) : ContinuousOn (fun x => normSq0S g x 2 (hessTensorAt g (u a) x)) K :=
    fun x hx => (continuousAt_normSq_hessTensorAt_of_contMDiffOn g hU (hu a)
      (hKU hx)).continuousWithinAt
  have hHs : ContinuousOn (fun x => ∑ a, normSq0S g x 2 (hessTensorAt g (u a) x)) K :=
    continuousOn_finsetSum _ (fun a _ => hH a)
  have heint : IntegrableOn (fun x => |q x ^ 2 - 1|) K μ :=
    ((hqc.pow 2).sub continuousOn_const).abs.integrableOn_compact hK
  have hqint : IntegrableOn q K μ := hqc.integrableOn_compact hK
  have hpoint (x : M) : |q x - 1| ≤ |q x ^ 2 - 1| := by
    have hh := Real.abs_rpow_sub_one_mono_exponent (hq0 x)
      (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 2)
    simpa only [Real.rpow_one, Real.rpow_two] using hh
  have hq2 (x : M) : q x ^ 2 = Matrix.det (Matrix.of fun a b : Fin k =>
      g.inner x (gradFun g (u a) x) (gradFun g (u b) x)) :=
    norm_exterior_mfderiv_sq_eq_det_gram g u x
  have henergy : (∫ x in K, |q x ^ 2 - 1| ∂μ) ≤ ε * μ.real K := by
    simpa only [hq2] using hgram
  have hosc : (∫ x in K, |q x - 1| ∂μ) ≤ ε * μ.real K :=
    (integral_mono ((hqc.sub continuousOn_const).abs.integrableOn_compact hK) heint hpoint).trans
      henergy
  have hi1 : IntegrableOn (fun _ : M => (1 : ℝ)) K μ :=
    integrableOn_const hK.measure_lt_top.ne
  have hqbound : (∫ x in K, q x ∂μ) ≤ (1 + ε) * μ.real K := by
    calc
      _ ≤ ∫ x in K, 1 + |q x ^ 2 - 1| ∂μ := by
        apply integral_mono hqint (hi1.add heint)
        intro x
        change q x ≤ 1 + |q x ^ 2 - 1|
        linarith [le_abs_self (q x - 1), hpoint x]
      _ = μ.real K + ∫ x in K, |q x ^ 2 - 1| ∂μ := by
        rw [integral_add hi1 heint, setIntegral_const]
        simp only [smul_eq_mul, mul_one]
      _ ≤ μ.real K + ε * μ.real K := add_le_add le_rfl henergy
      _ = _ := by ring
  have hbint : (∫ x in K, b x ∂μ) =
      (k : ℝ) * κ * (∫ x in K, q x ∂μ) +
        L ^ (k - 2) * (k : ℝ) * ∫ x in K, ∑ a, normSq0S g x 2 (hessTensorAt g (u a) x) ∂μ := by
    dsimp only [b]
    rw [integral_add (hqint.const_mul _) ((hHs.integrableOn_compact hK).const_mul _)]
    simp only [integral_const_mul]
  apply hσmass.trans (ENNReal.ofReal_le_ofReal _)
  rw [hbint]
  have hqmul := mul_le_mul_of_nonneg_left hqbound
    (mul_nonneg (Nat.cast_nonneg k) hκ)
  change (∫ x in K, ∑ a, normSq0S g x 2 (hessTensorAt g (u a) x) ∂μ) ≤ τ * μ.real K at hhess
  have hHmul := mul_le_mul_of_nonneg_left hhess
    (mul_nonneg (pow_nonneg hL0 (k - 2)) (Nat.cast_nonneg k))
  have hoscD := mul_le_mul_of_nonneg_left hosc hD
  change _ ≤ (D * ε + 2 * (k : ℝ) * κ * (1 + ε) +
    2 * L ^ (k - 2) * (k : ℝ) * τ) * μ.real K
  nlinarith only [hqmul, hHmul, hoscD]
end DifferentialGeometry
