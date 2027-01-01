/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.HarmonicExteriorDistribution
import CheegerColdingNaber.Analysis.Elliptic.LocalHarmonicExteriorWeakCutoff
import CheegerColdingNaber.Analysis.SpecialFunctions.PowerOscillation
import CheegerColdingNaber.Geometry.Metric.GradientExteriorRestriction

/-! Quantitative entire-domain variation on the original open harmonic domain. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology BigOperators ENNReal NNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Integral.Measure Integral.DivergenceTheorem Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- An ambient weak cutoff with smooth lower barriers bounds the full native
Jordan variation on the original open harmonic domain, in the original volume. -/
theorem exists_locallyFinite_jordan_harmonic_exterior_on_open_weak_variation_le
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    {k : ℕ} (u : Fin k → M → ℝ)
    (hu : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) U)
    (hharm : ∀ a, ∀ x ∈ U, laplacian (LeviCivita g) g (u a) x = 0)
    {L κ : ℝ} (hL0 : 0 ≤ L) (hκ : 0 ≤ κ)
    (hL : ∀ x ∈ U, ∀ a,
      Real.sqrt (g.inner x (gradFun g (u a) x) (gradFun g (u a) x)) ≤ L)
    (hRic : ricciBoundedBelowOn g U (-κ))
    {χ : M → ℝ} {K A : Set M} (hK : IsCompact K) (hKU : K ⊆ U)
    (hA : IsOpen A) (hAK : A ⊆ K) {D : ℝ} (hD : 0 ≤ D) {Λ : ℝ≥0}
    (hχ : ∀ x y, edist (χ x) (χ y) ≤ (Λ : ENNReal) * riemannianEDistOf g x y)
    (hχK : tsupport χ ⊆ interior K)
    (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∀ x, χ x ≤ 1) (hχA : EqOn χ (fun _ => 1) A)
    (hsupp : ∀ x ∈ U, ∃ ψ : M → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ψ x ∧ ψ x = χ x ∧
      (∀ᶠ y in 𝓝 x, ψ y ≤ χ y) ∧ -D ≤ laplacian (LeviCivita g) g ψ x)
    {ε τ : ℝ}
    (hgram : (∫ x in K, |Matrix.det (Matrix.of fun a b : Fin k =>
      g.inner x (gradFun g (u a) x) (gradFun g (u b) x)) - 1|
        ∂riemannianVolumeMeasure I M g) ≤ ε * (riemannianVolumeMeasure I M g).real K)
    (hhess : (∫ x in K, ∑ a, normSq0S g x 2 (hessTensorAt g (u a) x)
      ∂riemannianVolumeMeasure I M g) ≤ τ * (riemannianVolumeMeasure I M g).real K) :
    letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    letI : MeasurableSpace U := borel U
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let q : M → ℝ := fun x =>
      letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
      letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
      ‖exteriorPower.ιMulti ℝ k (show Fin k → TangentSpace I x →L[ℝ] ℝ from
        fun a => mfderiv I 𝓘(ℝ, ℝ) (u a) x)‖;
    let b := fun x => (k : ℝ) * κ * q x +
      L ^ (k - 2) * (k : ℝ) * ∑ a, normSq0S g x 2 (hessTensorAt g (u a) x);
    ∃ P N : Measure U, P.Regular ∧ N.Regular ∧
      IsFiniteMeasureOnCompacts P ∧ IsFiniteMeasureOnCompacts N ∧ P ⟂ₘ N ∧
      N ≤ (riemannianVolumeMeasure I U (g.restrictOpen U)).withDensity
        (fun x : U => ENNReal.ofReal (b (x : M))) ∧
      N.singularPart (riemannianVolumeMeasure I U (g.restrictOpen U)) = 0 ∧
      P.singularPart (riemannianVolumeMeasure I U (g.restrictOpen U))
        (frontier {x : U | q (x : M) = 0})ᶜ = 0 ∧
      (P + N) ((Subtype.val : U → M) ⁻¹' A) ≤ ENNReal.ofReal
        ((D * (L ^ k - 1 + ε) + 2 * (k : ℝ) * κ * (1 + ε) +
          2 * L ^ (k - 2) * (k : ℝ) * τ) * (riemannianVolumeMeasure I M g).real K) ∧
      ∀ φ : C^∞⟮I, U; ℝ⟯, HasCompactSupport (φ : U → ℝ) →
        (∫ x : U, q (x : M) * ΔG (g.restrictOpen U) φ x
          ∂riemannianVolumeMeasure I U (g.restrictOpen U)) =
          (∫ x, φ x ∂P) - ∫ x, φ x ∂N := by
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
  obtain ⟨P, N, hPr, hNr, hPf, hNf, hPN, hN, hNs, hPs, hmass, ht⟩ :=
    exists_locallyFinite_jordan_harmonic_exterior_on_open_weak_cutoff_estimate
      g U u hu hharm hL0 hκ hL hRic hK hKU hA hAK hD hχ hχK hχ0 hχ1 hχA hsupp
  refine ⟨P, N, hPr, hNr, hPf, hNf, hPN, hN, hNs, hPs, ?_, ht⟩
  change (P + N) ((Subtype.val : U → M) ⁻¹' A) ≤ ENNReal.ofReal
    (D * (∫ x in K, L ^ k - q x ∂μ) + 2 * ∫ x in K, b x ∂μ) at hmass
  have hq0 (x : M) : 0 ≤ q x := by
    let : NormedSpace ℝ (TangentSpace I x) := inferInstance
    let : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
    exact norm_nonneg _
  have he := contMDiffOn_norm_exterior_mfderiv_sq g u U.isOpen hu
  change ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => q x ^ 2) U at he
  have hqc : ContinuousOn q K := by
    have hh := (he.continuousOn.mono hKU).sqrt
    simpa only [Real.sqrt_sq (hq0 _)] using hh
  have hH (a : Fin k) : ContinuousOn (fun x => normSq0S g x 2 (hessTensorAt g (u a) x)) K :=
    fun x hx => (continuousAt_normSq_hessTensorAt_of_contMDiffOn g U.isOpen (hu a)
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
  have hdeficit : (∫ x in K, L ^ k - q x ∂μ) ≤ (L ^ k - 1 + ε) * μ.real K := by
    have hci : IntegrableOn (fun _ : M => L ^ k - 1) K μ :=
      continuousOn_const.integrableOn_compact hK
    calc
      _ ≤ ∫ x in K, (L ^ k - 1) + |q x ^ 2 - 1| ∂μ := by
        apply integral_mono ((continuousOn_const.sub hqc).integrableOn_compact hK)
          (hci.add heint)
        intro x
        change L ^ k - q x ≤ (L ^ k - 1) + |q x ^ 2 - 1|
        linarith [neg_le_abs (q x - 1), hpoint x]
      _ = (L ^ k - 1) * μ.real K + ∫ x in K, |q x ^ 2 - 1| ∂μ := by
        rw [integral_add hci heint, setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ _ := by nlinarith only [henergy]
  have hbint : (∫ x in K, b x ∂μ) =
      (k : ℝ) * κ * (∫ x in K, q x ∂μ) +
        L ^ (k - 2) * (k : ℝ) * ∫ x in K, ∑ a, normSq0S g x 2 (hessTensorAt g (u a) x) ∂μ := by
    dsimp only [b]
    rw [integral_add (hqint.const_mul _) ((hHs.integrableOn_compact hK).const_mul _)]
    simp only [integral_const_mul]
  apply hmass.trans (ENNReal.ofReal_le_ofReal _)
  rw [hbint]
  have hqmul := mul_le_mul_of_nonneg_left hqbound
    (mul_nonneg (Nat.cast_nonneg k) hκ)
  change (∫ x in K, ∑ a, normSq0S g x 2 (hessTensorAt g (u a) x) ∂μ) ≤ τ * μ.real K at hhess
  have hHmul := mul_le_mul_of_nonneg_left hhess
    (mul_nonneg (pow_nonneg hL0 (k - 2)) (Nat.cast_nonneg k))
  have hdefD := mul_le_mul_of_nonneg_left hdeficit hD
  change _ ≤ (D * (L ^ k - 1 + ε) + 2 * (k : ℝ) * κ * (1 + ε) +
    2 * L ^ (k - 2) * (k : ℝ) * τ) * μ.real K
  nlinarith only [hqmul, hHmul, hdefD]
end DifferentialGeometry
