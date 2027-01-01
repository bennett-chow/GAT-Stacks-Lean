/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.RelativeGaussianFirstMoment
import RicciFlow.Analysis.Heat.Evolving.TerminalVolumeWeight
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensityIntegrability

/-! # Actual moving-volume first moments from a normalized Gaussian bound -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff ENNReal Topology
namespace RicciFlow.Analysis.Integration
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A normalized Gaussian bound gives genuine first-moment integrability
in a different actual metric volume, with the volume change controlled by an
upper metric comparison. The estimate remains uniform over the center. -/
theorem moving_gaussian_first_moment_bound
    (q g : SmoothRiemannianMetric I M) (hq : RiemannianMetricComplete q) (p : M)
    {κ C c s S Λ : ℝ} (hκ : 0 ≤ κ) (hC : 0 ≤ C) (hc : 0 < c)
    (hs : 0 < s) (hsS : s ≤ S) (hΛ : 0 < Λ)
    (hRic : ∀ x : M, ∀ v : TangentSpace I x,
      -(((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2) * q.inner x v v ≤ ricciTensor q x v v)
    (hmetric : ∀ x : M, ∀ v : TangentSpace I x, g.inner x v v ≤ Λ * q.inner x v v)
    {f : M → ℝ} (hm : Measurable f) (hf : ∀ x, 0 ≤ f x)
    (hb : ∀ x, f x ≤ C / (riemannianVolumeMeasure I M q).real (riemannianBallOf q p s) *
      Real.exp (-(riemannianEDistOf q p x).toReal ^ 2 / (c * s ^ 2))) :
    let n := Module.finrank ℝ E
    Integrable (fun x => f x * (riemannianEDistOf q p x).toReal)
      (riemannianVolumeMeasure I M g) ∧
      (∫ x, f x * (riemannianEDistOf q p x).toReal ∂riemannianVolumeMeasure I M g) ≤
        Real.sqrt (Λ ^ n) * C * (1 + 2 * c * S ^ 2) *
          gaussianGrowthBound n (2 ^ n) (κ * ((n : ℝ) - 1)) (2 * c) S := by
  let n := Module.finrank ℝ E
  let μ := riemannianVolumeMeasure I M q
  let V := μ.real (riemannianBallOf q p s)
  let d := fun x => (riemannianEDistOf q p x).toReal
  let ρ := riemannianVolumeDensity q g
  let A := Real.sqrt (Λ ^ n) * C
  let G := fun x => V⁻¹ * d x * Real.exp (-d x ^ 2 / (c * s ^ 2))
  let Q := (1 + 2 * c * s ^ 2) * gaussianGrowthBound n (2 ^ n)
    (κ * ((n : ℝ) - 1)) (2 * c) S
  have hA : 0 ≤ A := mul_nonneg (Real.sqrt_nonneg _) hC
  have hd : Measurable d := ENNReal.measurable_toReal.comp
    (continuous_riemannianEDist q p).measurable
  have hρ : Measurable ρ := (riemannianVolumeDensity_contMDiff q g).continuous.measurable
  have hWm : Measurable (fun x => ρ x * (f x * d x)) := hρ.mul (hm.mul hd)
  have hW0 (x : M) : 0 ≤ ρ x * (f x * d x) :=
    mul_nonneg (riemannianVolumeDensity_pos q g x).le (mul_nonneg (hf x) ENNReal.toReal_nonneg)
  have hpoint (x : M) : ρ x * (f x * d x) ≤ A * G x := by
    have hp := mul_le_mul (riemannianVolumeDensity_le_of_inner_le q g hΛ x (hmetric x))
      (hb x) (hf x) (Real.sqrt_nonneg _)
    have h := mul_le_mul_of_nonneg_right hp (ENNReal.toReal_nonneg : 0 ≤ d x)
    dsimp only [A, G, V, μ, n, ρ, d] at *
    simp only [div_eq_mul_inv] at h ⊢
    nlinarith only [h]
  have hG : ∫⁻ x, ENNReal.ofReal (G x) ∂μ ≤ ENNReal.ofReal Q :=
    actual_relative_gaussian_first_moment_le q hq p hκ hc hs hsS hRic
  have hW : ∫⁻ x, ENNReal.ofReal (ρ x * (f x * d x)) ∂μ ≤ ENNReal.ofReal (A * Q) := by
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal (A * G x) ∂μ :=
        lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (hpoint x))
      _ = ENNReal.ofReal A * ∫⁻ x, ENNReal.ofReal (G x) ∂μ := by
        simp_rw [ENNReal.ofReal_mul hA]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal A * ENNReal.ofReal Q := mul_le_mul_right hG _
      _ = _ := (ENNReal.ofReal_mul hA).symm
  have hi : Integrable (fun x => ρ x * (f x * d x)) μ := by
    refine ⟨hWm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hW0)]
    exact hW.trans_lt ENNReal.ofReal_lt_top
  have hfi : Integrable (fun x => f x * d x) (riemannianVolumeMeasure I M g) := by
    rw [integrable_riemannianVolumeMeasure_iff q g]
    exact hi
  refine ⟨hfi, ?_⟩
  have hB0 : 0 ≤ gaussianGrowthBound n (2 ^ n) (κ * ((n : ℝ) - 1)) (2 * c) S := by
    unfold gaussianGrowthBound
    positivity
  have hAQ : 0 ≤ A * Q := mul_nonneg hA (by dsimp only [Q]; positivity)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hW0)] at hW
  have hreal := (ENNReal.ofReal_le_ofReal_iff hAQ).mp hW
  rw [integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul q g]
  apply hreal.trans
  have hs2 : s ^ 2 ≤ S ^ 2 := sq_le_sq₀ hs.le (hs.le.trans hsS) |>.mpr hsS
  have hh := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hs2 (by positivity : 0 ≤ 2 * c)) hA
  have hh' := mul_le_mul_of_nonneg_right
    (add_le_add_left hh A) hB0
  dsimp only [A, Q, n] at *
  nlinarith only [hh']

end RicciFlow.Analysis.Integration
