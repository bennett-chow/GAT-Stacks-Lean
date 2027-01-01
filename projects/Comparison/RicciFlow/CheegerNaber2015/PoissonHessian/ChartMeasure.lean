/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.Ellipticity
import RicciFlow.Analysis.Integration.Measure.EuclideanParamDensity
import Mathlib.Analysis.Matrix.Spectrum

/-! # Volume and integral comparison in uniformly elliptic harmonic coordinates -/

noncomputable section
open Set Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal Matrix
namespace DifferentialGeometry.PoissonHessian
open HarmonicRadius Integral.Measure

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M]
local notation "Xn" => Coordinates n

section BorelModel
private local instance : MeasurableSpace Xn := borel Xn
private local instance : BorelSpace Xn := ⟨rfl⟩

/-- Uniform length bounds compare the genuine chart Jacobian, with respect to standard
Euclidean Lebesgue measure, to the nth powers of the length factors. -/
theorem normalized_paramDensity_bounds {g : SmoothRiemannianMetric (𝓡 n) M}
    {φ : Xn → M} {U : Set Xn} {m L : ℝ} (he : IsUniformlyEllipticOn g φ U m L)
    {z : Xn} (hz : z ∈ U) :
    m ^ n ≤ (Measure.addHaarScalarFactor (modelHaar (E := Xn)) volume : ℝ) * paramDensity g φ z ∧
      (Measure.addHaarScalarFactor (modelHaar (E := Xn)) volume : ℝ) * paramDensity g φ z ≤
        L ^ n := by
  classical
  let G : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => coefficient g φ i j z
  have hG : G.IsHermitian := by
    ext i j
    exact g.symm _ _ _
  have hq (v : Xn) : g.inner (φ z) (mfderiv (𝓡 n) (𝓡 n) φ z v) (mfderiv (𝓡 n) (𝓡 n) φ z v) =
      star (⇑v) ⬝ᵥ (G *ᵥ ⇑v) := by
    rw [inner_mfderiv_eq_coefficient_sum]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp [G, mul_comm]
  have heig (i : Fin n) : m ^ 2 ≤ hG.eigenvalues i ∧ hG.eigenvalues i ≤ L ^ 2 := by
    let v := hG.eigenvectorBasis i
    have h1 := he.lower z hz v
    have h2 := he.upper z hz v
    rw [hq,show ‖v‖ = 1 from hG.eigenvectorBasis.orthonormal.1 i,one_pow,mul_one] at h1 h2
    rw [hG.eigenvalues_eq]
    exact ⟨h1,h2⟩
  have hdet : (m ^ n) ^ 2 ≤ G.det ∧ G.det ≤ (L ^ n) ^ 2 := by
    rw [hG.det_eq_prod_eigenvalues,pow_right_comm m n 2,pow_right_comm L n 2]
    constructor
    · simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => sq_nonneg m)
        (fun i _ => (heig i).1)
    · simpa using Finset.prod_le_prod₀ (s := Finset.univ)
        (fun i _ => (sq_nonneg m).trans (heig i).1) (fun i _ => (heig i).2)
  have hJ := modelHaarScalarFactor_mul_paramDensity g φ z (EuclideanSpace.basisFun (Fin n) ℝ)
  have heq : (Measure.addHaarScalarFactor (modelHaar (E := Xn)) volume : ℝ) * paramDensity g φ z =
      Real.sqrt G.det := by
    simpa only [EuclideanSpace.basisFun_apply, G, coefficient] using hJ
  rw [heq]
  exact ⟨by simpa only [Real.sqrt_sq (pow_nonneg he.lower_pos.le n)] using Real.sqrt_le_sqrt hdet.1,
    by simpa only [Real.sqrt_sq (pow_nonneg he.upper_nonneg n)] using Real.sqrt_le_sqrt hdet.2⟩

variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Two-sided comparison of nonnegative integrals on corresponding measurable sets.
The coordinate integrand is evaluated on the same points as its intrinsic counterpart. -/
private theorem chart_lintegral_bounds_borel {g : SmoothRiemannianMetric (𝓡 n) M} {φ : Xn → M}
    {U A : Set Xn} {m L : ℝ} (he : IsUniformlyEllipticOn g φ U m L)
    (hU : IsOpen U) (hA : MeasurableSet A) (hAU : A ⊆ U)
    (hφ : ContMDiffOn (𝓡 n) (𝓡 n) 1 φ U) (hinj : InjOn φ A) (F : M → ℝ≥0∞)
    (hF : AEMeasurable F ((riemannianVolumeMeasure (𝓡 n) M g).restrict (φ '' A))) :
    ENNReal.ofReal (m ^ n) * (∫⁻ z in A, F (φ z)) ≤
      (∫⁻ y in φ '' A, F y ∂riemannianVolumeMeasure (𝓡 n) M g) ∧
      (∫⁻ y in φ '' A, F y ∂riemannianVolumeMeasure (𝓡 n) M g) ≤
        ENNReal.ofReal (L ^ n) * (∫⁻ z in A, F (φ z)) := by
  let c : ℝ := Measure.addHaarScalarFactor (modelHaar (E := Xn)) volume
  have hc : 0 ≤ c := NNReal.coe_nonneg _
  have hHaar : modelHaar (E := Xn) = ENNReal.ofReal c • (volume : Measure Xn) := by
    let b := stdOrthonormalBasis ℝ Xn
    dsimp only [c]
    rw [modelHaar_addHaarScalarFactor_eq_abs_det b]
    exact modelHaar_eq_det_smul_volume b
  rw [lintegral_image_eq_lintegral_paramDensity_mul g hU hA hAU hφ hinj F hF,
    hHaar,Measure.restrict_smul,lintegral_smul_measure,smul_eq_mul]
  simp only [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  constructor
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) hA] with z hz
    rw [← mul_assoc,← ENNReal.ofReal_mul hc]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (normalized_paramDensity_bounds he (hAU hz)).1)
      le_rfl
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) hA] with z hz
    rw [← mul_assoc,← ENNReal.ofReal_mul hc]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (normalized_paramDensity_bounds he (hAU hz)).2)
      le_rfl

end BorelModel

variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Lebesgue integral comparison using the caller's standard Borel model of Euclidean space. -/
theorem chart_lintegral_bounds [mX : MeasurableSpace Xn] [bX : BorelSpace Xn]
    {g : SmoothRiemannianMetric (𝓡 n) M} {φ : Xn → M} {U A : Set Xn} {m L : ℝ}
    (he : IsUniformlyEllipticOn g φ U m L) (hU : IsOpen U) (hA : MeasurableSet A) (hAU : A ⊆ U)
    (hφ : ContMDiffOn (𝓡 n) (𝓡 n) 1 φ U) (hinj : InjOn φ A) (F : M → ℝ≥0∞)
    (hF : AEMeasurable F ((riemannianVolumeMeasure (𝓡 n) M g).restrict (φ '' A))) :
    ENNReal.ofReal (m ^ n) * (∫⁻ z in A, F (φ z)) ≤
      (∫⁻ y in φ '' A, F y ∂riemannianVolumeMeasure (𝓡 n) M g) ∧
      (∫⁻ y in φ '' A, F y ∂riemannianVolumeMeasure (𝓡 n) M g) ≤
        ENNReal.ofReal (L ^ n) * (∫⁻ z in A, F (φ z)) := by
  have hm : mX = borel Xn := bX.measurable_eq
  subst mX
  exact chart_lintegral_bounds_borel he hU hA hAU hφ hinj F hF

end DifferentialGeometry.PoissonHessian
