/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.Nash
import RicciFlow.Bamler.Score.Fisher
import RicciFlow.Analysis.Heat.Evolving.Poincare
import RicciFlow.Analysis.Integration.ManifoldDerivative
/-!
# Actual pointed Nash basepoint estimates

EntropyRevision iteration136, thm:nash-fisher; Bamler arXiv:2008.07093v3,
Thm_NN_dependence and Prop_NN_more_basic. All objects use the same supplied K.
The covariance calculation differentiates both density and potential.
The gradient curvature corollaries retain the separately supplied target energy.
Basic kernel existence does not supply that Perelman input. Spatial estimates
include t=b; heat-operator identities use s<t<b without off-slab extension.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Score
namespace RicciFlow.Bamler.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
include I in
omit [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] in
private theorem basepointSecondCountable : SecondCountableTopology M := by
  let : SecondCountableTopology H := I.secondCountableTopology
  exact ChartedSpace.secondCountable_of_sigmaCompact H M
private local instance basepointVolumeFinite (g : ℝ → SmoothRiemannianMetric I M) (s : ℝ) :
    IsFiniteMeasure (sliceVolume g s) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g s)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [CompactSpace M] in
private theorem mvfderiv_mul_log {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) (hp : 0 < f x) (v : TangentSpace I x) :
    mvfderiv I (fun z => f z * Real.log (f z)) x v =
      f x * (Real.log (f x)+1) * mvfderiv I (fun z => Real.log (f z)) x v := by
  have hlog := Real.hasDerivAt_log hp.ne'
  have hmul := Real.hasDerivAt_mul_log hp.ne'
  have hl := mvfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := I)
    (f := f) (g := Real.log) x hlog.differentiableAt.mdifferentiableAt hf v
  have hm := mvfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := I)
    (f := f) (g := fun r : ℝ => r * Real.log r) x
    hmul.differentiableAt.mdifferentiableAt hf v
  rw [mvfderiv_real_model_eq_fderiv,hlog.hasFDerivAt.fderiv,
    ← mvfderiv_real_eq_mfderiv I f x v] at hl
  rw [mvfderiv_real_model_eq_fderiv,hmul.hasFDerivAt.fderiv,
    ← mvfderiv_real_eq_mfderiv I f x v] at hm
  simp only [Function.comp_def,ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul] at hl hm
  rw [hm,hl]
  field_simp

/-- The actual normalized logarithmic kernel potential on the earlier sample. -/
def kernelPotential (_g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (s t : ℝ) (x y : M) : ℝ :=
  -Real.log (K x t y s) - (Module.finrank ℝ E : ℝ) / 2 * Real.log (4*Real.pi*(t - s))

variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
include hK has hst htb

omit [I.Boundaryless] in
/-- The actual earlier-variable potential is smooth at every strict gap. -/
theorem kernelPotential_contMDiff (x : M) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (kernelPotential g K s t x) := by
  have hk : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => K x t y s) :=
    (hK.smooth.contMDiff_spatial has hst htb).comp
      (contMDiff_const.prodMk contMDiff_id)
  have hl : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => Real.log (K x t y s)) := by
    intro y
    exact (Real.contDiffAt_log.mpr (hK.positive s t has hst htb x y).ne').comp_contMDiffAt
      (f := fun y => K x t y s) (x := y) hk.contMDiffAt
  exact hl.neg.sub_const _

/-- The source spatial entropy is smooth through the terminal slab endpoint. -/
theorem pointedNashEntropy_contMDiff :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (pointedNashEntropy g K s t) := by
  let : SecondCountableTopology M := basepointSecondCountable (I := I)
  have hk := hK.smooth.contMDiff_spatial has hst htb
  have hl : ContMDiff (I.prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : M × M => Real.log (K q.1 t q.2 s)) := by
    intro q
    exact (Real.contDiffAt_log.mpr (hK.positive s t has hst htb q.1 q.2).ne').comp_contMDiffAt
      (f := fun q : M × M => K q.1 t q.2 s) (x := q) hk.contMDiffAt
  have hi := (hk.mul hl).integral_smul_continuous (sliceVolume g s) _
    (fun _ => (1 : ℝ)) continuous_const
  simp only [one_smul] at hi
  exact (hi.neg.sub_const _).sub_const _

omit [I.Boundaryless] in
/-- The fixed-reference entropy agrees with the potential expectation normalization. -/
theorem pointedNashEntropy_eq_integral_potential (x : M) :
    pointedNashEntropy g K s t x =
      (∫ y, kernelPotential g K s t x y ∂conjugateKernelMeasure g K t x s) -
        (Module.finrank ℝ E : ℝ) / 2 := by
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  have hc : Continuous (fun y => Real.log (K x t y s)) :=
    ((hK.smooth.contMDiff_spatial has hst htb).continuous.comp
      (continuous_const.prodMk continuous_id)).log
      (fun y => (hK.positive s t has hst htb x y).ne')
  have hi : Integrable (fun y => Real.log (K x t y s)) (conjugateKernelMeasure g K t x s) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold kernelPotential
  have hn : Integrable (fun y => -Real.log (K x t y s))
      (conjugateKernelMeasure g K t x s) := hi.neg
  rw [integral_sub hn (integrable_const _),integral_neg,integral_const]
  simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  have hk : Continuous (fun y => K x t y s) :=
    (hK.smooth.contMDiff_spatial has hst htb).continuous.comp
      (continuous_const.prodMk continuous_id)
  rw [conjugateKernelMeasure_of_lt g K hst,
    integral_withDensity_eq_integral_toReal_smul hk.measurable.ennreal_ofReal (by simp)]
  simp only [ENNReal.toReal_ofReal (hK.positive s t has hst htb x _).le,smul_eq_mul]
  rfl

/-- Differentiating both the kernel and its potential leaves their actual score pairing. -/
theorem pointedNashEntropy_directional_eq_score (x : M) (v : TangentSpace I x) :
    mvfderiv I (pointedNashEntropy g K s t) x v =
      ∫ y, kernelPotential g K s t x y * kernelScore (I := I) K t s x v y
        ∂conjugateKernelMeasure g K t x s := by
  let : SecondCountableTopology M := basepointSecondCountable (I := I)
  let ν := conjugateKernelMeasure g K t x s
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  have hk := hK.smooth.contMDiff_spatial has hst htb
  have hl : ContMDiff (I.prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : M × M => Real.log (K q.1 t q.2 s)) := by
    intro q
    exact (Real.contDiffAt_log.mpr (hK.positive s t has hst htb q.1 q.2).ne').comp_contMDiffAt
      (f := fun q : M × M => K q.1 t q.2 s) (x := q) hk.contMDiffAt
  have hr : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun z => ∫ y, K z t y s * Real.log (K z t y s) ∂sliceVolume g s) := by
    simpa only [one_smul,Pi.mul_apply] using (hk.mul hl).integral_smul_continuous (sliceVolume g s)
      _ (fun _ => (1 : ℝ)) continuous_const
  have hraw := MeasureTheory.SmoothIntegral.mfderiv_integral_of_contMDiff
    (sliceVolume g s) (fun z y => K z t y s * Real.log (K z t y s))
    ((hk.mul hl).of_le (by simp)) x v
  have hraw' : mvfderiv I
      (fun z => ∫ y, K z t y s * Real.log (K z t y s) ∂sliceVolume g s) x v =
      ∫ y, K x t y s * (Real.log (K x t y s)+1) * kernelScore (I := I) K t s x v y
        ∂sliceVolume g s := by
    rw [mvfderiv_real_eq_mfderiv,hraw]
    apply integral_congr_ae
    filter_upwards with y
    have hc := mvfderiv_mul_log ((hk.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable
      (by simp) x) (hK.positive s t has hst htb x y) v
    exact hc
  have hdiff : mvfderiv I (pointedNashEntropy g K s t) x v =
      -(∫ y, K x t y s * (Real.log (K x t y s)+1) * kernelScore (I := I) K t s x v y
        ∂sliceVolume g s) := by
    unfold pointedNashEntropy
    rw [mvfderiv_fun_sub ((hr.neg.sub_const _).mdifferentiable (by simp) x) mdifferentiableAt_const,
      mvfderiv_fun_sub (hr.neg.mdifferentiable (by simp) x) mdifferentiableAt_const]
    simp only [mvfderiv_const,sub_zero]
    change mvfderiv I (- (fun z => ∫ y, K z t y s * Real.log (K z t y s)
      ∂sliceVolume g s)) x v = _
    rw [mvfderiv_neg]
    exact congrArg Neg.neg hraw'
  have hq : Continuous (kernelScore (I := I) K t s x v) :=
    (kernelScore_contMDiff hK has hst htb x v).continuous
  have hlog : Continuous (fun y => Real.log (K x t y s)) :=
    hl.continuous.comp (continuous_const.prodMk continuous_id)
  have hqint : Integrable (kernelScore (I := I) K t s x v) ν :=
    hq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have heint : Integrable (fun y =>
      (Real.log (K x t y s)+1)*kernelScore (I := I) K t s x v y) ν :=
    ((hlog.add_const 1).mul hq).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he : (∫ y, (Real.log (K x t y s)+1)*kernelScore (I := I) K t s x v y ∂ν) =
      ∫ y, K x t y s * (Real.log (K x t y s)+1) * kernelScore (I := I) K t s x v y
        ∂sliceVolume g s := by
    have hkc : Continuous (fun y => K x t y s) :=
      hk.continuous.comp (continuous_const.prodMk continuous_id)
    dsimp only [ν]
    rw [conjugateKernelMeasure_of_lt g K hst,
      integral_withDensity_eq_integral_toReal_smul hkc.measurable.ennreal_ofReal (by simp)]
    simp only [ENNReal.toReal_ofReal (hK.positive s t has hst htb x _).le,smul_eq_mul,mul_assoc]
  rw [hdiff,← he]
  have hp (y : M) : kernelPotential g K s t x y * kernelScore (I := I) K t s x v y =
      -((Real.log (K x t y s)+1)*kernelScore (I := I) K t s x v y) +
        (1-(Module.finrank ℝ E : ℝ) / 2*Real.log (4*Real.pi*(t - s))) *
          kernelScore (I := I) K t s x v y := by
    unfold kernelPotential
    ring
  simp_rw [hp]
  have hn : Integrable (fun y => -((Real.log (K x t y s)+1)*kernelScore (I := I) K t s x v y))
      (conjugateKernelMeasure g K t x s) := heint.neg
  have hj : Integrable (fun y => (1-(Module.finrank ℝ E : ℝ) / 2*Real.log (4*Real.pi*(t - s))) *
      kernelScore (I := I) K t s x v y) (conjugateKernelMeasure g K t x s) := hqint.const_mul _
  rw [integral_add hn hj,integral_neg,integral_const_mul,
    kernelScore_centered hK has hst htb,mul_zero,add_zero]
end RicciFlow.Bamler.Entropy

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Score
namespace RicciFlow.Bamler.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
include hK has hst htb

/-- Freeze the actual earlier potential only after evaluating its source pole. -/
theorem pointedNashEntropy_directional_eq_frozen_potential (x : M) (v : TangentSpace I x) :
    mvfderiv I (pointedNashEntropy g K s t) x v =
      mvfderiv I (kernelEvolution g K s (kernelPotential g K s t x) t) x v := by
  rw [pointedNashEntropy_directional_eq_score hK has hst htb]
  have h := kernelEvolution_directional_eq_score hK has hst htb
    (kernelPotential g K s t x) (kernelPotential_contMDiff hK has hst htb x).continuous x v
  exact h.symm

/-- The actual Nash source derivative is the centered potential-score pairing. -/
theorem pointedNashEntropy_directional_eq_covariance (x : M) (v : TangentSpace I x) :
    mvfderiv I (pointedNashEntropy g K s t) x v =
      ∫ y, (kernelPotential g K s t x y -
        ∫ z, kernelPotential g K s t x z ∂conjugateKernelMeasure g K t x s) *
        kernelScore (I := I) K t s x v y ∂conjugateKernelMeasure g K t x s := by
  rw [pointedNashEntropy_directional_eq_frozen_potential hK has hst htb]
  have h := kernelEvolution_directional_eq_covariance hK has hst htb
    (kernelPotential g K s t x) (kernelPotential_contMDiff hK has hst htb x).continuous x v
  rw [hK.kernelEvolution_eq_integral has hst.le htb] at h
  exact h

/-- Cauchy-Schwarz controls the actual Nash derivative by the actual potential variance. -/
theorem pointedNashEntropy_directional_sq_le_variance_fisher (x : M) (v : TangentSpace I x) :
    (mvfderiv I (pointedNashEntropy g K s t) x v)^2 ≤
      ProbabilityTheory.variance (kernelPotential g K s t x) (conjugateKernelMeasure g K t x s) /
        (2*(t - s)) * kernelFisherForm hK has hst htb x v v := by
  rw [pointedNashEntropy_directional_eq_frozen_potential hK has hst htb]
  exact kernelEvolution_directional_sq_le_variance_fisher hK has hst htb
    (kernelPotential g K s t x) (kernelPotential_contMDiff hK has hst htb x).continuous x v

/-- The actual Fisher upper bound gives the sharp source gradient-variance bound. -/
theorem pointedNashEntropy_gradient_sq_le_variance
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x : M) :
    (g t).inner x (gradientFun (g t) (pointedNashEntropy g K s t) x)
      (gradientFun (g t) (pointedNashEntropy g K s t) x) ≤
        ProbabilityTheory.variance (kernelPotential g K s t x)
          (conjugateKernelMeasure g K t x s) / (2*(t - s)) := by
  let V := gradientFun (g t) (pointedNashEntropy g K s t) x
  have h := pointedNashEntropy_directional_sq_le_variance_fisher hK has hst htb x V
  rw [← inner_gradientFun (g t) (pointedNashEntropy g K s t) x V] at h
  have hf := kernelFisherForm_le_metric hK hg has hst htb hSR x V
  have hv : 0 ≤ ProbabilityTheory.variance (kernelPotential g K s t x)
      (conjugateKernelMeasure g K t x s) / (2*(t - s)) := by
    exact div_nonneg (ProbabilityTheory.variance_nonneg _ _) (by positivity)
  have h' := h.trans (mul_le_mul_of_nonneg_left hf hv)
  change ((g t).inner x V V)^2 ≤ _ at h'
  change (g t).inner x V V ≤ _
  nlinarith [metric_inner_self_nonneg (g t) x V]

/-- Forward Poincare transfers the actual earlier potential energy to the source gradient. -/
theorem pointedNashEntropy_gradient_sq_le_potential_energy
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x : M) :
    (g t).inner x (gradientFun (g t) (pointedNashEntropy g K s t) x)
      (gradientFun (g t) (pointedNashEntropy g K s t) x) ≤
        ∫ y, (g s).inner y (gradientFun (g s) (kernelPotential g K s t x) y)
          (gradientFun (g s) (kernelPotential g K s t x) y) ∂conjugateKernelMeasure g K t x s := by
  apply (pointedNashEntropy_gradient_sq_le_variance hK has hst htb hg hSR x).trans
  apply (div_le_iff₀ (by positivity : 0 < 2*(t - s))).mpr
  have hp := (kernelEvolution_two_poincare hK hg has hst htb
    (kernelPotential g K s t x) (kernelPotential_contMDiff hK has hst htb x) hSR x).2
  simpa only [mul_comm] using hp
end RicciFlow.Bamler.Entropy

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Score
namespace RicciFlow.Bamler.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
include hK has hst htb


omit [I.Boundaryless] in
/-- The separately supplied target energy bounds the actual earlier gradient energy. -/
theorem kernelPotential_energy_le_of_target_energy
    (x : M) (Rmin : ℝ) (hR : ∀ y, Rmin ≤ metricScalarAt (g s) y)
    (hE : (t - s) * (∫ y, (g s).inner y
      (gradientFun (g s) (kernelPotential g K s t x) y)
      (gradientFun (g s) (kernelPotential g K s t x) y) + metricScalarAt (g s) y
      ∂conjugateKernelMeasure g K t x s) ≤ (Module.finrank ℝ E : ℝ) / 2) :
    (∫ y, (g s).inner y (gradientFun (g s) (kernelPotential g K s t x) y)
      (gradientFun (g s) (kernelPotential g K s t x) y)
      ∂conjugateKernelMeasure g K t x s) ≤ (Module.finrank ℝ E : ℝ)/(2*(t - s)) - Rmin := by
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  have hf := kernelPotential_contMDiff hK has hst htb x
  have hc : Continuous (fun y => (g s).inner y
      (gradientFun (g s) (kernelPotential g K s t x) y)
      (gradientFun (g s) (kernelPotential g K s t x) y)) :=
    TangentBundle.continuous_g_inner_of_smooth_sections (g s)
    ⟨_,gradientFun_smooth (g s) hf⟩ ⟨_,gradientFun_smooth (g s) hf⟩
  have hi := hc.integrable_of_hasCompactSupport (μ := conjugateKernelMeasure g K t x s)
    (HasCompactSupport.of_compactSpace _)
  have hr := (metricScalar_smooth (g s)).continuous.integrable_of_hasCompactSupport
    (μ := conjugateKernelMeasure g K t x s)
    (HasCompactSupport.of_compactSpace _)
  have hmean : Rmin ≤ ∫ y, metricScalarAt (g s) y ∂conjugateKernelMeasure g K t x s := by
    calc Rmin = ∫ _ : M, Rmin ∂conjugateKernelMeasure g K t x s := by simp
         _ ≤ _ := integral_mono (integrable_const _) hr hR
  rw [integral_add hi hr] at hE
  apply (le_sub_iff_add_le).mpr
  apply (le_div_iff₀ (by positivity : 0 < 2*(t - s))).mpr
  nlinarith

/-- Conditional Nash gradient estimate: the target energy remains an explicit obligation. -/
theorem pointedNashEntropy_gradient_sq_le_of_target_energy
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x : M) (Rmin : ℝ) (hR : ∀ y, Rmin ≤ metricScalarAt (g s) y)
    (hE : (t - s) * (∫ y, (g s).inner y
      (gradientFun (g s) (kernelPotential g K s t x) y)
      (gradientFun (g s) (kernelPotential g K s t x) y) + metricScalarAt (g s) y
      ∂conjugateKernelMeasure g K t x s) ≤ (Module.finrank ℝ E : ℝ) / 2) :
    (g t).inner x (gradientFun (g t) (pointedNashEntropy g K s t) x)
      (gradientFun (g t) (pointedNashEntropy g K s t) x) ≤
        (Module.finrank ℝ E : ℝ)/(2*(t - s)) - Rmin :=
  (pointedNashEntropy_gradient_sq_le_potential_energy hK has hst htb hg hSR x).trans
    (kernelPotential_energy_le_of_target_energy hK has hst htb x Rmin hR hE)

/-- Conditional earlier-potential variance bound, including nonpositive curvature bounds. -/
theorem kernelPotential_variance_le_of_target_energy
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x : M) (Rmin : ℝ) (hR : ∀ y, Rmin ≤ metricScalarAt (g s) y)
    (hE : (t - s) * (∫ y, (g s).inner y
      (gradientFun (g s) (kernelPotential g K s t x) y)
      (gradientFun (g s) (kernelPotential g K s t x) y) + metricScalarAt (g s) y
      ∂conjugateKernelMeasure g K t x s) ≤ (Module.finrank ℝ E : ℝ) / 2) :
    ProbabilityTheory.variance (kernelPotential g K s t x)
      (conjugateKernelMeasure g K t x s) ≤ (Module.finrank ℝ E : ℝ)-2*(t - s)*Rmin := by
  have hp := (kernelEvolution_two_poincare hK hg has hst htb
    (kernelPotential g K s t x) (kernelPotential_contMDiff hK has hst htb x) hSR x).2
  have he := kernelPotential_energy_le_of_target_energy hK has hst htb x Rmin hR hE
  have hmul := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*(t - s))
  have hd : 2*(t - s)*((Module.finrank ℝ E : ℝ)/(2*(t - s))-Rmin) =
      (Module.finrank ℝ E : ℝ)-2*(t - s)*Rmin := by field_simp [sub_ne_zero.mpr hst.ne']
  rw [hd] at hmul
  exact hp.trans hmul
end RicciFlow.Bamler.Entropy

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Score RicciFlow.Bamler.Entropy
namespace RicciFlow.Bamler.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t < b)
include hK has hst htb

/-- No flow equation is needed for the dimensional lower bound on BoxN. -/
theorem pointedNashEntropy_heatOperator_lower_bound (x : M) :
    -(Module.finrank ℝ E : ℝ)/(2*(t - s)) ≤
      deriv (fun r => pointedNashEntropy g K s r x) t -
        laplacian (LeviCivita (g t)) (g t) (pointedNashEntropy g K s t) x := by
  rw [pointedNashEntropy_heatOperator_eq_fisherTrace hK has hst htb]
  have hf : 0 ≤ kernelFisherTrace hK has hst htb.le x := by
    rw [kernelFisherTrace_eq_integral]
    exact mul_nonneg (by positivity) (integral_nonneg (fun y => metric_inner_self_nonneg _ _ _))
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Combining the independently checked actual Fisher bound gives BoxN<=0. -/
theorem pointedNashEntropy_heatOperator_nonpos
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hSR : ∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun u => (g u).inner y V V) q)
    (x : M) :
    deriv (fun r => pointedNashEntropy g K s r x) t -
      laplacian (LeviCivita (g t)) (g t) (pointedNashEntropy g K s t) x ≤ 0 := by
  let A : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
    (metricFlatEquiv (g t) x).symm.toLinearMap.comp (kernelFisherForm hK has hst htb.le x)
  have hp (v : TangentSpace I x) : (g t).inner x (A v) v =
      kernelFisherForm hK has hst htb.le x v v := by
    change metricFlatEquiv (g t) x ((metricFlatEquiv (g t) x).symm
      (kernelFisherForm hK has hst htb.le x v)) v = _
    rw [LinearEquiv.apply_symm_apply]
  have hh := linearMap_trace_nonneg_of_metric_inner_apply_self_nonneg
    (g t) x (LinearMap.id - A) (fun v => by
      simp only [LinearMap.sub_apply,LinearMap.id_apply,map_sub,sub_apply,hp]
      exact sub_nonneg.mpr (kernelFisherForm_le_metric hK hg has hst htb.le hSR x v))
  rw [map_sub,LinearMap.trace_id] at hh
  change 0 ≤ (Module.finrank ℝ E : ℝ) - kernelFisherTrace hK has hst htb.le x at hh
  rw [pointedNashEntropy_heatOperator_eq_fisherTrace hK has hst htb]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)


/-- The metric-raised Fisher deficit has the exact signed Nash heat trace. -/
theorem pointedNashEntropy_heatOperator_eq_deficitTrace (x : M) :
    deriv (fun r => pointedNashEntropy g K s r x) t -
      laplacian (LeviCivita (g t)) (g t) (pointedNashEntropy g K s t) x =
      -LinearMap.trace ℝ (TangentSpace I x) (LinearMap.id -
        (metricFlatEquiv (g t) x).symm.toLinearMap.comp
          (kernelFisherForm hK has hst htb.le x)) / (2*(t - s)) := by
  rw [pointedNashEntropy_heatOperator_eq_fisherTrace hK has hst htb,map_sub,LinearMap.trace_id]
  change (kernelFisherTrace hK has hst htb.le x - (Module.finrank ℝ E : ℝ)) / (2*(t - s)) =
    -((Module.finrank ℝ E : ℝ)-kernelFisherTrace hK has hst htb.le x) / (2*(t - s))
  ring
end RicciFlow.Bamler.Entropy
