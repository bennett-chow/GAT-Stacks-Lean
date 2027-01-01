/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.GaussianInverse
import RicciFlow.Geometry.Measure.IndicatorApproximation
import RicciFlow.MeasureTheory.Integral.BoundedMultiplier
import RicciFlow.Bamler.Score.Calculus
import RicciFlow.Probability.Gaussian.Moments
import RicciFlow.Probability.Gaussian.VectorMoments
import DifferentialGeometry.Geometry.Metric.EuclideanChart
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
/-!
# Gaussian bounds for actual kernel scores

The same supplied kernel defines the logarithmic score, probability measure,
heat evolution and directional covariance. Smooth unit-interval tests are
extended to every Borel set by genuine L1 approximation. Kernel existence and
pseudolocality remain separate workstreams.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter Manifold MeasureTheory ProbabilityTheory
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Score
namespace RicciFlow.Bamler.Score
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- The sharp profile bound for smooth unit-interval tests and arbitrary tangent vectors. -/
theorem abs_integral_kernelScore_mul_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hbound : ∀ y, φ y ∈ Icc (0 : ℝ) 1)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x : M) (v : TangentSpace I x) :
    |∫ y, φ y * kernelScore K t s x v y ∂conjugateKernelMeasure g K t x s| ≤
      Real.sqrt ((g t).inner x v v) *
        (standardGaussianProfile (∫ y, φ y ∂conjugateKernelMeasure g K t x s) /
          Real.sqrt (2*(t-s))) := by
  have hgrad := kernelEvolution_gradient_le_gaussianProfile hK hg has hst htb hφ hbound hSR x
  rw [← kernelEvolution_directional_eq_score hK has hst htb φ hφ.continuous x v,
    ← hK.kernelEvolution_eq_integral has hst.le htb x]
  change |mvfderiv (I := I) (kernelEvolution g K s φ t) x v| ≤ _
  rw [← inner_gradientFun (g t) (kernelEvolution g K s φ t) x v]
  calc
    _ ≤ Real.sqrt ((g t).inner x
        (gradientFun (g t) (kernelEvolution g K s φ t) x)
        (gradientFun (g t) (kernelEvolution g K s φ t) x)) *
        Real.sqrt ((g t).inner x v v) :=
      SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic (g t) x _ v
    _ ≤ (standardGaussianProfile (kernelEvolution g K s φ t x) /
        Real.sqrt (2*(t-s))) * Real.sqrt ((g t).inner x v v) :=
      mul_le_mul_of_nonneg_right hgrad (Real.sqrt_nonneg _)
    _ = _ := mul_comm _ _
/-- Actual score integrals over every measurable set, with the full tangent norm factor. -/
theorem abs_integral_kernelScore_set_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x : M) (v : TangentSpace I x) {A : Set M} (hA : MeasurableSet A) :
    |∫ y in A, kernelScore K t s x v y ∂conjugateKernelMeasure g K t x s| ≤
      Real.sqrt ((g t).inner x v v) *
        (standardGaussianProfile ((conjugateKernelMeasure g K t x s).real A) /
          Real.sqrt (2*(t-s))) := by
  let μ := conjugateKernelMeasure g K t x s
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  obtain ⟨f,hf⟩ := exists_smooth_unit_indicator_approximation (I := I) μ hA
  have hfi (n : ℕ) : Integrable (f n) μ :=
    (hf.smooth n).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm : Tendsto (fun n => ∫ y, f n y ∂μ) atTop (𝓝 (μ.real A)) := by
    have h := tendsto_integral_of_L1' (A.indicator (fun _ => (1 : ℝ)))
      (Eventually.of_forall hfi) hf.tendsto_eLpNorm
    rw [show (∫ y, A.indicator (fun _ => (1 : ℝ)) y ∂μ) = μ.real A from
      integral_indicator_one hA] at h
    exact h
  have hP : Tendsto (fun n => standardGaussianProfile (∫ y, f n y ∂μ)) atTop
      (𝓝 (standardGaussianProfile (μ.real A))) := by
    apply (continuousOn_standardGaussianProfile (μ.real A)
      ⟨measureReal_nonneg,measureReal_le_one⟩).tendsto.comp
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hm,Eventually.of_forall fun n => ?_⟩
    constructor
    · exact integral_nonneg (fun y => (hf.mem_Icc n y).1)
    · simpa using integral_mono (hfi n) (integrable_const (1 : ℝ))
        (fun y => (hf.mem_Icc n y).2)
  have hscore : Integrable (kernelScore K t s x v) μ :=
    (kernelScore_contMDiff hK has hst htb x v).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hL := tendsto_integral_mul_of_tendstoInMeasure_bounded
    (fun n => (hf.smooth n).continuous.aestronglyMeasurable (μ := μ))
    (C := 1) (fun n => Eventually.of_forall fun y => by
      rw [abs_of_nonneg (hf.mem_Icc n y).1]; exact (hf.mem_Icc n y).2)
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hf.tendsto_eLpNorm) hscore
  have he : (fun y => A.indicator (fun _ => (1 : ℝ)) y * kernelScore K t s x v y) =
      A.indicator (kernelScore K t s x v) := by
    funext y
    by_cases hy : y ∈ A <;> simp [hy]
  rw [he,integral_indicator hA] at hL
  exact le_of_tendsto_of_tendsto hL.abs
    ((hP.div_const (Real.sqrt (2*(t-s)))).const_mul (Real.sqrt ((g t).inner x v v)))
    (Eventually.of_forall fun n =>
      abs_integral_kernelScore_mul_le hK hg has hst htb (hf.smooth n) (hf.mem_Icc n) hSR x v)
/-- Bamler equation (4.5), with absolute value and exact heat normalization. -/
theorem abs_integral_kernelScore_set_le_of_unit
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x : M) (v : TangentSpace I x) (hv : (g t).inner x v v = 1)
    {A : Set M} (hA : MeasurableSet A) :
    |∫ y in A, kernelScore K t s x v y ∂conjugateKernelMeasure g K t x s| ≤
      standardGaussianProfile ((conjugateKernelMeasure g K t x s).real A) /
        Real.sqrt (2*(t-s)) := by
  simpa only [hv,Real.sqrt_one,one_mul] using
    abs_integral_kernelScore_set_le hK hg has hst htb hSR x v hA
/-- Conditional sharp directional score moment for every real exponent at least one.
This is the Gamma-constant strengthening in EntropyRevision cor:score-moments of
Bamler arXiv:2008.07093v3 Proposition4.2. The measure and score use the same kernel. -/
theorem integral_abs_rpow_kernelScore_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x : M) (v : TangentSpace I x) (hv : (g t).inner x v v = 1)
    {p : ℝ} (hp : 1 ≤ p) :
    (t-s)^(p/2) * (∫ y, |kernelScore K t s x v y|^p ∂conjugateKernelMeasure g K t x s) ≤
      Real.Gamma ((p+1)/2) / Real.sqrt Real.pi := by
  let μ := conjugateKernelMeasure g K t x s
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  have hc := (kernelScore_contMDiff hK has hst htb x v).continuous
  have hi : Integrable (kernelScore K t s x v) μ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hτ : 0 < t-s := sub_pos.mpr hst
  have hd : 0 < Real.sqrt (2*(t-s)) := Real.sqrt_pos.mpr (by linarith)
  have h := integrable_and_integral_abs_rpow_le_of_gaussian_set_bound hc.measurable hi
    (kernelScore_centered hK has hst htb x v) (one_div_pos.mpr hd) (fun A hA => by
      have hb := (le_abs_self _).trans
        (abs_integral_kernelScore_set_le_of_unit hK hg has hst htb hSR x v hv hA)
      simpa only [μ,one_div,div_eq_mul_inv,mul_comm,one_mul] using hb) hp
  have he : (t-s)^(p/2) * (1/Real.sqrt (2*(t-s)))^p * (2:ℝ)^(p/2) = 1 := by
    rw [one_div, Real.inv_rpow hd.le, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by linarith : 0 ≤ 2*(t-s)),
      show (1/2:ℝ)*p = p/2 by ring,
      Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hτ.le]
    have h₁ := Real.rpow_pos_of_pos hτ (p/2)
    have h₂ := Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) (p/2)
    field_simp
  calc
    _ ≤ (t-s)^(p/2) * ((1/Real.sqrt (2*(t-s)))^p *
        ((2:ℝ)^(p/2) * Real.Gamma ((p+1)/2) / Real.sqrt Real.pi)) :=
      mul_le_mul_of_nonneg_left h.2 (Real.rpow_nonneg hτ.le _)
    _ = ((t-s)^(p/2) * (1/Real.sqrt (2*(t-s)))^p * (2:ℝ)^(p/2)) *
        (Real.Gamma ((p+1)/2) / Real.sqrt Real.pi) := by ring
    _ = _ := by rw [he, one_mul]

/-- Conditional subgaussian exponential moment of the actual unit-direction score,
with the heat normalization exp(l²/(4(t-s))). Both signs and zero are included. -/
theorem integral_exp_kernelScore_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x : M) (v : TangentSpace I x) (hv : (g t).inner x v v = 1) (l : ℝ) :
    (∫ y, Real.exp (l * kernelScore K t s x v y) ∂conjugateKernelMeasure g K t x s) ≤
      Real.exp (l^2 / (4*(t-s))) := by
  let μ := conjugateKernelMeasure g K t x s
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  have hc := (kernelScore_contMDiff hK has hst htb x v).continuous
  have hi : Integrable (kernelScore K t s x v) μ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hd : 0 < Real.sqrt (2*(t-s)) := Real.sqrt_pos.mpr (by linarith)
  have h := integrable_and_integral_exp_le_of_gaussian_set_bound hc.measurable hi
    (kernelScore_centered hK has hst htb x v) (one_div_pos.mpr hd) (fun A hA => by
      have hb := (le_abs_self _).trans
        (abs_integral_kernelScore_set_le_of_unit hK hg has hst htb hSR x v hv hA)
      simpa only [μ,one_div,div_eq_mul_inv,mul_comm,one_mul] using hb) l
  have he : (1 / Real.sqrt (2*(t-s)))^2 * l^2 / 2 = l^2 / (4*(t-s)) := by
    rw [div_pow,one_pow,Real.sq_sqrt (by linarith : 0 ≤ 2*(t-s))]
    field_simp
    ring
  simpa only [he] using h.2
/-- Conditional sharp vector score moment, in every positive finite dimension and for
all real exponents at least one. The norm is that of the actual later-pole logarithmic
gradient, and the probability measure uses the same supplied evolving heat kernel. -/
theorem integral_rpow_kernelLogGradient_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (hn : 0 < Module.finrank ℝ E) (x : M) {p : ℝ} (hp : 1 ≤ p) :
    (t-s)^(p/2) *
      (∫ y, (Real.sqrt ((g t).inner x
        (gradientFun (g t) (fun z => Real.log (K z t y s)) x)
        (gradientFun (g t) (fun z => Real.log (K z t y s)) x))) ^ p
        ∂conjugateKernelMeasure g K t x s) ≤
      Real.Gamma (((Module.finrank ℝ E : ℝ) + p)/2) /
        Real.Gamma ((Module.finrank ℝ E : ℝ)/2) := by
  classical
  let μ := conjugateKernelMeasure g K t x s
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  let J := Fin (Module.finrank ℝ E)
  let : Nonempty J := Fin.pos_iff_nonempty.mp hn
  let F := metricEuclideanFrame (g t) x
  let Q : M → EuclideanSpace ℝ J := fun y =>
    F.symm (gradientFun (g t) (fun z => Real.log (K z t y s)) x)
  have hpair (y : M) (z : EuclideanSpace ℝ J) :
      inner ℝ (Q y) z = kernelScore K t s x (F z) y := by
    rw [← metricEuclideanFrame_inner (g t) x]
    change (g t).inner x (F (F.symm _)) (F z) = _
    rw [ContinuousLinearEquiv.apply_symm_apply, inner_gradientFun]
    rfl
  have hQ : Continuous Q := by
    have hc (i : J) : Continuous (fun y => (Q y) i) := by
      have he : (fun y => (Q y) i) =
          kernelScore K t s x (F (EuclideanSpace.basisFun J ℝ i)) := by
        funext y
        rw [← EuclideanSpace.inner_basisFun_real, hpair]
      rw [he]
      exact (kernelScore_contMDiff hK has hst htb x _).continuous
    exact (PiLp.continuous_toLp 2 (fun _ : J => ℝ)).comp (continuous_pi hc)
  have hi : Integrable (fun y => ‖Q y‖ ^ p) μ :=
    (hQ.norm.rpow_const (fun _ => Or.inr (by linarith))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hτ : 0 < t-s := sub_pos.mpr hst
  have hd : 0 < Real.sqrt (2*(t-s)) := Real.sqrt_pos.mpr (by linarith)
  let A := (1 / Real.sqrt (2*(t-s))) ^ p *
    ((2 : ℝ) ^ (p/2) * Real.Gamma ((p+1)/2) / Real.sqrt Real.pi)
  have hdir (z : EuclideanSpace ℝ J) :
      (∫ y, |inner ℝ (Q y) z| ^ p ∂μ) ≤ A * ‖z‖ ^ p := by
    by_cases hz : z = 0
    · simp [hz, Real.zero_rpow (by linarith : p ≠ 0)]
    have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hc := (kernelScore_contMDiff hK has hst htb x (F z)).continuous
    have hzi : Integrable (kernelScore K t s x (F z)) μ :=
      hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h := integrable_and_integral_abs_rpow_le_of_gaussian_set_bound hc.measurable hzi
      (kernelScore_centered hK has hst htb x (F z)) (div_pos hzpos hd)
      (fun S hS => by
        have hb := (le_abs_self _).trans
          (abs_integral_kernelScore_set_le hK hg has hst htb hSR x (F z) hS)
        rw [metricEuclideanFrame_sqrt] at hb
        simpa only [μ, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hb) hp
    simp_rw [hpair]
    calc
      _ ≤ (‖z‖ / Real.sqrt (2*(t-s))) ^ p *
          ((2 : ℝ) ^ (p/2) * Real.Gamma ((p+1)/2) / Real.sqrt Real.pi) := h.2
      _ = A * ‖z‖ ^ p := by
        dsimp [A]
        rw [Real.div_rpow (norm_nonneg _) hd.le, one_div, Real.inv_rpow hd.le]
        ring
  have hv := integral_norm_rpow_le_of_directional_moments hQ.measurable
    (by linarith : 0 < p) hi hdir
  have hnorm (y : M) : ‖Q y‖ =
      Real.sqrt ((g t).inner x
        (gradientFun (g t) (fun z => Real.log (K z t y s)) x)
        (gradientFun (g t) (fun z => Real.log (K z t y s)) x)) :=
    metricEuclideanFrame_symm_norm (g t) x _
  have he : (t-s)^(p/2) * (1/Real.sqrt (2*(t-s)))^p * (2:ℝ)^(p/2) = 1 := by
    rw [one_div, Real.inv_rpow hd.le, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by linarith : 0 ≤ 2*(t-s)),
      show (1/2:ℝ)*p = p/2 by ring,
      Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hτ.le]
    have h₁ := Real.rpow_pos_of_pos hτ (p/2)
    have h₂ := Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) (p/2)
    field_simp
  have hG : Real.Gamma ((p+1)/2) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos (by linarith))
  have hπ : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
  simp only [J, Fintype.card_fin] at hv
  simp_rw [hnorm] at hv
  calc
    _ ≤ (t-s)^(p/2) * (A *
        (Real.sqrt Real.pi * Real.Gamma (((Module.finrank ℝ E : ℝ) + p)/2) /
          (Real.Gamma ((p+1)/2) * Real.Gamma ((Module.finrank ℝ E : ℝ)/2)))) :=
      mul_le_mul_of_nonneg_left hv (Real.rpow_nonneg hτ.le _)
    _ = ((t-s)^(p/2) * (1/Real.sqrt (2*(t-s)))^p * (2:ℝ)^(p/2)) *
        (Real.Gamma (((Module.finrank ℝ E : ℝ) + p)/2) /
          Real.Gamma ((Module.finrank ℝ E : ℝ)/2)) := by
      dsimp [A]
      field_simp
    _ = _ := by rw [he, one_mul]

end RicciFlow.Bamler.Score
