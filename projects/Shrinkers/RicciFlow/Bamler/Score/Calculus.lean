/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelMeasure
import RicciFlow.MeasureTheory.Information.ManifoldFisherForm
import RicciFlow.MeasureTheory.ConditionalMean
import RicciFlow.MeasureTheory.Information.ManifoldDensityHessian

/-!
# Score covariance for a supplied evolving heat kernel

EntropyRevision iteration136, lem:score-identities and prop:covariance.
Every result is conditional on the explicit IsEvolvingHeatKernel g a b K.
The same K supplies the earlier probability, heat evolution, logarithmic score
and normalized Fisher form. No existence scaffold is imported. The test is
frozen before differentiating the pole; no super-Ricci or Fisher bound is assumed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving
open scoped Topology Manifold ContDiff
namespace RicciFlow.Bamler.Score
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- The actual later-pole logarithmic derivative of the supplied kernel. -/
def kernelScore (K : KernelFunction M) (t s : ℝ) (x : M)
    (v : TangentSpace I x) (y : M) : ℝ :=
  manifoldDensityScore I (fun z y => K z t y s) x v y

/-- The score is additive in the fixed tangent vector. -/
theorem kernelScore_add (K : KernelFunction M) (t s : ℝ) (x : M)
    (v w : TangentSpace I x) (y : M) :
    kernelScore K t s x (v+w) y = kernelScore K t s x v y + kernelScore K t s x w y :=
  map_add (mfderiv I 𝓘(ℝ,ℝ) (fun z => Real.log (K z t y s)) x) v w

/-- The score scales linearly with the fixed tangent vector. -/
theorem kernelScore_smul (K : KernelFunction M) (t s : ℝ) (x : M)
    (c : ℝ) (v : TangentSpace I x) (y : M) :
    kernelScore K t s x (c • v) y = c * kernelScore K t s x v y :=
  map_smul (mfderiv I 𝓘(ℝ,ℝ) (fun z => Real.log (K z t y s)) x) c v

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
include I in
omit [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] in
private theorem compactSecondCountable : SecondCountableTopology M := by
  let : SecondCountableTopology H := I.secondCountableTopology
  exact ChartedSpace.secondCountable_of_sigmaCompact H M
private local instance volumeFinite (g : ℝ → SmoothRiemannianMetric I M) (s : ℝ) :
    IsFiniteMeasure (sliceVolume g s) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g s)

variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
  (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
include hK has hst htb

omit [I.Boundaryless] in
/-- Conditional on the canonical kernel, its actual score is smooth in the sample. -/
theorem kernelScore_contMDiff (x : M) (v : TangentSpace I x) :
    ContMDiff I 𝓘(ℝ,ℝ) ∞ (kernelScore K t s x v) :=
  contMDiff_manifoldDensityScore (fun z y => K z t y s)
    (hK.smooth.contMDiff_spatial has hst htb) (hK.positive s t has hst htb) x v

/-- Differentiating the actual mass-one law centers the actual logarithmic score. -/
theorem kernelScore_centered (x : M) (v : TangentSpace I x) :
    (∫ y, kernelScore K t s x v y ∂conjugateKernelMeasure g K t x s) = 0 := by
  let : SecondCountableTopology M := compactSecondCountable (I := I)
  rw [conjugateKernelMeasure_of_lt g K hst]
  exact integral_manifoldDensityScore_eq_zero_of_contMDiff (sliceVolume g s)
    (fun z y => K z t y s) ((hK.smooth.contMDiff_spatial has hst htb).of_le (by simp))
    (hK.positive s t has hst htb) (hK.mass s t has hst htb) x v

/-- The actual evolution of any continuous fixed test is smooth in the later pole. -/
theorem kernelEvolution_contMDiff (φ : M → ℝ) (hφ : Continuous φ) :
    ContMDiff I 𝓘(ℝ,ℝ) ∞ (kernelEvolution g K s φ t) := by
  let : SecondCountableTopology M := compactSecondCountable (I := I)
  have h := contMDiff_integral_manifold_density (sliceVolume g s)
    (fun z y => K z t y s) (hK.smooth.contMDiff_spatial has hst htb)
    (hK.positive s t has hst htb) φ hφ
  have he : kernelEvolution g K s φ t = fun x => ∫ y, φ y
      ∂(sliceVolume g s).withDensity (fun y => ENNReal.ofReal (K x t y s)) := by
    funext x
    rw [hK.kernelEvolution_eq_integral has hst.le htb, conjugateKernelMeasure_of_lt g K hst]
  rw [he]
  exact h

/-- Differentiating the actual same-kernel heat evolution gives score covariance. -/
theorem kernelEvolution_directional_eq_covariance
    (φ : M → ℝ) (hφ : Continuous φ) (x : M) (v : TangentSpace I x) :
    mfderiv I 𝓘(ℝ,ℝ) (kernelEvolution g K s φ t) x v =
      ∫ y, (φ y - kernelEvolution g K s φ t x) * kernelScore K t s x v y
        ∂conjugateKernelMeasure g K t x s := by
  let : SecondCountableTopology M := compactSecondCountable (I := I)
  have he : kernelEvolution g K s φ t = fun z => ∫ y, φ y
      ∂(sliceVolume g s).withDensity (fun y => ENNReal.ofReal (K z t y s)) := by
    funext z
    rw [hK.kernelEvolution_eq_integral has hst.le htb, conjugateKernelMeasure_of_lt g K hst]
  rw [he, conjugateKernelMeasure_of_lt g K hst]
  exact manifold_density_integral_directional_eq_covariance_of_contMDiff (sliceVolume g s)
    (fun z y => K z t y s) ((hK.smooth.contMDiff_spatial has hst htb).of_le (by simp))
    (hK.positive s t has hst htb) (hK.mass s t has hst htb) φ hφ x v

/-- Centering identifies the same derivative with the uncentered score pairing. -/
theorem kernelEvolution_directional_eq_score
    (φ : M → ℝ) (hφ : Continuous φ) (x : M) (v : TangentSpace I x) :
    mfderiv I 𝓘(ℝ,ℝ) (kernelEvolution g K s φ t) x v =
      ∫ y, φ y * kernelScore K t s x v y ∂conjugateKernelMeasure g K t x s := by
  let : IsProbabilityMeasure (conjugateKernelMeasure g K t x s) :=
    hK.isProbabilityMeasure_conjugate has hst.le htb x
  have hq := (kernelScore_contMDiff hK has hst htb x v).continuous
  have hi : Integrable (fun y => φ y * kernelScore K t s x v y)
      (conjugateKernelMeasure g K t x s) :=
    (hφ.mul hq).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun y => kernelEvolution g K s φ t x * kernelScore K t s x v y)
      (conjugateKernelMeasure g K t x s) :=
    (hq.const_mul (kernelEvolution g K s φ t x)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [kernelEvolution_directional_eq_covariance hK has hst htb φ hφ x v]
  simp_rw [sub_mul]
  rw [integral_sub hi hj, integral_const_mul, kernelScore_centered hK has hst htb,
    mul_zero, sub_zero]

/-- The normalized Fisher form is built from the actual score and same earlier measure. -/
def kernelFisherForm (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  (2 * (t-s)) • manifoldDensityFisherForm (sliceVolume g s) (fun z y => K z t y s)
    ((hK.smooth.contMDiff_spatial has hst htb).of_le (by simp))
    (hK.positive s t has hst htb) x

omit [I.Boundaryless] in
/-- Evaluation recovers the actual normalized Fisher integral, with scale2(t-s). -/
theorem kernelFisherForm_apply (x : M) (v w : TangentSpace I x) :
    kernelFisherForm hK has hst htb x v w =
      2 * (t-s) * ∫ y, kernelScore K t s x v y * kernelScore K t s x w y
        ∂conjugateKernelMeasure g K t x s := by
  rw [conjugateKernelMeasure_of_lt g K hst]
  rfl

omit [I.Boundaryless] in
/-- Symmetry of the normalized actual score form. -/
theorem kernelFisherForm_symm (x : M) (v w : TangentSpace I x) :
    kernelFisherForm hK has hst htb x v w = kernelFisherForm hK has hst htb x w v := by
  simp only [kernelFisherForm_apply, mul_comm]

omit [I.Boundaryless] in
/-- The normalized Fisher form is nonnegative at every positive gap. -/
theorem kernelFisherForm_nonneg (x : M) (v : TangentSpace I x) :
    0 ≤ kernelFisherForm hK has hst htb x v v := by
  rw [kernelFisherForm_apply]
  exact mul_nonneg (mul_nonneg (by norm_num) (sub_pos.mpr hst).le)
    (integral_nonneg (fun y => mul_self_nonneg (kernelScore K t s x v y)))

/-- Freeze q at x,v before evolving it. Its expectation is zero at x, its variance
and gradient pairing are its actual second moment, and Fisher is2(t-s) times it. -/
theorem kernelEvolution_frozen_score (x : M) (v : TangentSpace I x) :
    let q := kernelScore K t s x v
    let ν := conjugateKernelMeasure g K t x s
    let u := kernelEvolution g K s q t
    let F := ∫ y, (q y)^2 ∂ν
    u x = 0 ∧ ProbabilityTheory.variance q ν = F ∧
      (g t).inner x v (gradientFun (g t) u x) = F ∧
      kernelFisherForm hK has hst htb x v v = 2 * (t-s) * F := by
  dsimp only
  have hq := (kernelScore_contMDiff hK has hst htb x v).continuous
  have hc := kernelScore_centered hK has hst htb x v
  have hu : kernelEvolution g K s (kernelScore K t s x v) t x = 0 := by
    rw [hK.kernelEvolution_eq_integral has hst.le htb]
    exact hc
  refine ⟨hu, ProbabilityTheory.variance_of_integral_eq_zero hq.measurable.aemeasurable hc,
    ?_, ?_⟩
  · rw [(g t).symm, inner_gradientFun]
    change mfderiv I 𝓘(ℝ,ℝ) (kernelEvolution g K s (kernelScore K t s x v) t) x v = _
    rw [kernelEvolution_directional_eq_score hK has hst htb _ hq]
    simp only [pow_two]
    rfl
  · rw [kernelFisherForm_apply hK has hst htb]
    simp only [pow_two]

/-- Score covariance and Cauchy-Schwarz give the canonical Fisher bound for the
actual derivative of any continuous fixed-test heat evolution. -/
theorem kernelEvolution_directional_sq_le_variance_fisher
    (φ : M → ℝ) (hφ : Continuous φ) (x : M) (v : TangentSpace I x) :
    (mvfderiv (I := I) (kernelEvolution g K s φ t) x v)^2 ≤
      ProbabilityTheory.variance φ (conjugateKernelMeasure g K t x s) /
        (2 * (t-s)) * kernelFisherForm hK has hst htb x v v := by
  let ν := conjugateKernelMeasure g K t x s
  let : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate has hst.le htb x
  have hq := (kernelScore_contMDiff hK has hst htb x v).continuous
  have hp : MemLp φ 2 ν := hφ.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hqp : MemLp (kernelScore K t s x v) 2 ν :=
    hq.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcs := ProbabilityTheory.covariance_sq_le_variance_mul_variance hp hqp
  have hc := kernelScore_centered hK has hst htb x v
  have hd := kernelEvolution_directional_eq_covariance hK has hst htb φ hφ x v
  rw [hK.kernelEvolution_eq_integral has hst.le htb] at hd
  have hcov : ProbabilityTheory.covariance φ (kernelScore K t s x v) ν =
      mfderiv I 𝓘(ℝ,ℝ) (kernelEvolution g K s φ t) x v := by
    rw [ProbabilityTheory.covariance]
    change (∫ y, (φ y - ∫ z, φ z ∂ν) *
      (kernelScore K t s x v y - ∫ z, kernelScore K t s x v z ∂ν) ∂ν) = _
    rw [hc]
    simp only [sub_zero]
    exact hd.symm
  rw [hcov, ProbabilityTheory.variance_of_integral_eq_zero hq.measurable.aemeasurable hc]
    at hcs
  rw [kernelFisherForm_apply hK has hst htb]
  have hn : 2 * (t-s) ≠ 0 := mul_ne_zero (by norm_num) (sub_pos.mpr hst).ne'
  rw [← mul_assoc, div_mul_cancel₀ _ hn]
  change (mvfderiv (I := I) (kernelEvolution g K s φ t) x v)^2 ≤
    ProbabilityTheory.variance φ ν * ∫ y, (kernelScore K t s x v y)^2
      ∂conjugateKernelMeasure g K t x s at hcs
  simpa only [pow_two] using hcs

/-- The actual source log-Hessian is integrable under the same conjugate measure. -/
theorem kernel_log_hessian_integrable (x : M) (v w : TangentSpace I x) :
    Integrable (fun y => hessFun (g t) (fun z => Real.log (K z t y s)) x v w)
      (conjugateKernelMeasure g K t x s) := by
  let : SecondCountableTopology M := compactSecondCountable (I := I)
  rw [conjugateKernelMeasure_of_lt g K hst]
  exact integrable_manifoldDensity_log_hessian (g t) (sliceVolume g s)
    (fun z y => K z t y s) (hK.smooth.contMDiff_spatial has hst htb)
    (hK.positive s t has hst htb) x v w

/-- The mean actual source log-Hessian is minus normalized Fisher divided by 2 tau.
This is conditional on the explicit supplied kernel, without a super-Ricci sign. -/
theorem integral_kernel_log_hessian (x : M) (v w : TangentSpace I x) :
    (∫ y, hessFun (g t) (fun z => Real.log (K z t y s)) x v w
      ∂conjugateKernelMeasure g K t x s) =
      -kernelFisherForm hK has hst htb x v w / (2 * (t-s)) := by
  let : SecondCountableTopology M := compactSecondCountable (I := I)
  rw [conjugateKernelMeasure_of_lt g K hst]
  rw [integral_manifoldDensity_log_hessian (g t) (sliceVolume g s)
    (fun z y => K z t y s) (hK.smooth.contMDiff_spatial has hst htb)
    (hK.positive s t has hst htb) (hK.mass s t has hst htb) x v w]
  change -manifoldDensityFisherForm _ _ _ _ x v w =
    -((2 * (t-s)) * manifoldDensityFisherForm _ _ _ _ x v w) / (2 * (t-s))
  have hn : 2 * (t-s) ≠ 0 := mul_ne_zero (by norm_num) (sub_pos.mpr hst).ne'
  exact (eq_div_iff hn).2 (by ring)

/-- The shifted actual source log-Hessian has mean equal to the Fisher deficit
of the later metric, divided by 2 tau; the integration measure uses the earlier metric. -/
theorem integral_kernel_shifted_log_hessian (x : M) (v w : TangentSpace I x) :
    (∫ y, hessFun (g t) (fun z => Real.log (K z t y s)) x v w +
      (g t).inner x v w / (2 * (t-s)) ∂conjugateKernelMeasure g K t x s) =
      ((g t).inner x v w - kernelFisherForm hK has hst htb x v w) / (2 * (t-s)) := by
  let : IsProbabilityMeasure (conjugateKernelMeasure g K t x s) :=
    hK.isProbabilityMeasure_conjugate has hst.le htb x
  rw [integral_add (kernel_log_hessian_integrable hK has hst htb x v w)
    (integrable_const _), integral_kernel_log_hessian hK has hst htb]
  have hc : (∫ _ : M, (g t).inner x v w / (2 * (t-s))
      ∂conjugateKernelMeasure g K t x s) = (g t).inner x v w / (2 * (t-s)) := by simp
  rw [hc]
  ring


end RicciFlow.Bamler.Score
