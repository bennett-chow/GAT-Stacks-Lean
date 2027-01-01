/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Measure.ComplexCapacityIntegrationByParts
import RicciFlow.Analysis.Integration.FourierWeight
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-!
# Actual source fields produce Fourier--Stein defects

Testing with exp(i s theta) yields a genuine weighted Green identity.
The defect is then bounded by the L1 errors div_mu v + theta/2 and
dtheta(v) - a. Cutoffs, smoothness, boundedness and integrability remain
explicit inputs; the singular-flow calibration producers are not asserted.
-/

noncomputable section
open Bundle MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.DivergenceTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


/-- Test actual weighted divergence against the smooth unit-modulus exponential. -/
theorem integral_weightedDivergence_mul_exp_eq_of_capacity
    (g : SmoothRiemannianMetric I M) {m : M → ℝ}
    (hm : ContMDiff I 𝓘(ℝ) ∞ m) (hmpos : ∀ x, 0 < m x)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (χ : ℕ → C^∞⟮I, M; ℝ⟯)
    (hχc : ∀ j, HasCompactSupport (χ j : M → ℝ))
    (hχ0 : ∀ j x, 0 ≤ χ j x) (hχ1 : ∀ j x, χ j x ≤ 1)
    [IsProbabilityMeasure ((riemannianVolumeMeasure I M g).withDensity
      (fun x => ENNReal.ofReal (m x)))]
    (hlim : ∀ᵐ x ∂(riemannianVolumeMeasure I M g).withDensity
      (fun x => ENNReal.ofReal (m x)),
      Tendsto (fun j => χ j x) atTop (𝓝 1))
    (he : ∀ j, Integrable
      (fun x => g.inner x (gradientFun g (χ j) x) (gradientFun g (χ j) x))
      ((riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))))
    (he0 : Tendsto (fun j => ∫ x,
      g.inner x (gradientFun g (χ j) x) (gradientFun g (χ j) x)
      ∂(riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x)))
      atTop (𝓝 0))
    {C : ℝ} (hC : 0 ≤ C) (hv : ∀ x, g.inner x (v x) (v x) ≤ C ^ 2)
    (hdiv : Integrable (weightedDivergence g m v)
      ((riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))))
    (θ : C^∞⟮I, M; ℝ⟯)
    (hdθ : Integrable (fun x => mvfderiv I θ x (v x))
      ((riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))))
    (s : ℝ) :
    (∫ x, (weightedDivergence g m v x : ℂ) *
      Complex.exp ((s * θ x : ℝ) * Complex.I)
      ∂(riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))) =
    -((s : ℂ) * Complex.I * ∫ x, (mvfderiv I θ x (v x) : ℂ) *
      Complex.exp ((s * θ x : ℝ) * Complex.I)
      ∂(riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))) := by
  let μ := (riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))
  let F : ℝ → ℂ := fun u => Complex.exp ((s * u : ℝ) * Complex.I)
  have hF : ContDiff ℝ ∞ F :=
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul
      contDiff_const).cexp
  let φ : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ :=
    ⟨fun x => F (θ x), hF.contMDiff.comp θ.contMDiff⟩
  have hFder (u : ℝ) : HasDerivAt F (F u * ((s : ℂ) * Complex.I)) u := by
    simpa [F] using
      ((((hasDerivAt_id u).const_mul s).ofReal_comp).mul_const Complex.I).cexp
  have hder (x : M) : mvfderiv I φ x (v x) =
      ((s : ℂ) * Complex.I) * ((mvfderiv I θ x (v x) : ℂ) * F (θ x)) := by
    change mvfderiv I (fun y => F (θ y)) x (v x) = _
    rw [mvfderiv_scalar_comp_apply (hFder (θ x))
      (θ.contMDiff.mdifferentiable (by simp) x)]
    simp only [Complex.real_smul]
    ring
  have hθmeas := θ.contMDiff.continuous.measurable.aemeasurable (μ := μ)
  have hprod := hdθ.mul_exp_ofReal_mul_I hθmeas s
  have hdir : Integrable (fun x => mvfderiv I φ x (v x)) μ := by
    simp_rw [hder]
    exact hprod.const_mul _
  have hgreen := integral_complex_directionalDerivative_eq_neg_of_capacity
    g hm hmpos v χ hχc hχ0 hχ1 hlim he he0 hC hv hdiv φ (by norm_num : (0 : ℝ) ≤ 1)
    (fun x => (Complex.norm_exp_ofReal_mul_I (s * θ x)).le) hdir
  simp_rw [hder] at hgreen
  rw [integral_const_mul] at hgreen
  have hp : (∫ x, φ x * (weightedDivergence g m v x : ℂ) ∂μ) =
      ∫ x, (weightedDivergence g m v x : ℂ) * F (θ x) ∂μ := by
    apply integral_congr_ae
    filter_upwards [] with x
    exact mul_comm _ _
  change ((s : ℂ) * Complex.I) *
      (∫ x, (mvfderiv I θ x (v x) : ℂ) * F (θ x) ∂μ) =
      -(∫ x, φ x * (weightedDivergence g m v x : ℂ) ∂μ) at hgreen
  rw [hp] at hgreen
  exact neg_eq_iff_eq_neg.mp hgreen.symm
end DifferentialGeometry.Integral.Measure
noncomputable section
open Bundle MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.DivergenceTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩



/-- Actual source score and directional errors control the Fourier--Stein defect. -/
theorem norm_fourierStein_defect_le_of_capacity
    (g : SmoothRiemannianMetric I M) {m : M → ℝ}
    (hm : ContMDiff I 𝓘(ℝ) ∞ m) (hmpos : ∀ x, 0 < m x)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (χ : ℕ → C^∞⟮I, M; ℝ⟯)
    (hχc : ∀ j, HasCompactSupport (χ j : M → ℝ))
    (hχ0 : ∀ j x, 0 ≤ χ j x) (hχ1 : ∀ j x, χ j x ≤ 1)
    [IsProbabilityMeasure ((riemannianVolumeMeasure I M g).withDensity
      (fun x => ENNReal.ofReal (m x)))]
    (hlim : ∀ᵐ x ∂(riemannianVolumeMeasure I M g).withDensity
      (fun x => ENNReal.ofReal (m x)),
      Tendsto (fun j => χ j x) atTop (𝓝 1))
    (he : ∀ j, Integrable
      (fun x => g.inner x (gradientFun g (χ j) x) (gradientFun g (χ j) x))
      ((riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))))
    (he0 : Tendsto (fun j => ∫ x,
      g.inner x (gradientFun g (χ j) x) (gradientFun g (χ j) x)
      ∂(riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x)))
      atTop (𝓝 0))
    {C : ℝ} (hC : 0 ≤ C) (hv : ∀ x, g.inner x (v x) (v x) ≤ C ^ 2)
    (hdiv : Integrable (weightedDivergence g m v)
      ((riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))))
    (θ : C^∞⟮I, M; ℝ⟯)
    (hdθ : Integrable (fun x => mvfderiv I θ x (v x))
      ((riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))))
    (hθ : Integrable (θ : M → ℝ)
      ((riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))))
    (a s : ℝ) :
    ‖∫ x, ((θ x : ℂ) - (2 * a * s : ℝ) * Complex.I) *
      Complex.exp ((s * θ x : ℝ) * Complex.I)
      ∂(riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))‖ ≤
    2 * (∫ x, |weightedDivergence g m v x + θ x / 2|
      ∂(riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))) +
    2 * |s| * ∫ x, |mvfderiv I θ x (v x) - a|
      ∂(riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x)) := by
  exact fourierStein_defect_le_of_green_identity hdiv hdθ hθ a s
    (integral_weightedDivergence_mul_exp_eq_of_capacity
      g hm hmpos v χ hχc hχ0 hχ1 hlim he he0 hC hv hdiv θ hdθ s)
end DifferentialGeometry.Integral.Measure
