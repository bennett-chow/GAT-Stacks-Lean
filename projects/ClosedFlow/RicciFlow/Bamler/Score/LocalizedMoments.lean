/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Score.Moments
import RicciFlow.Probability.Gaussian.LocalizedMoments

/-!
# Conditional localized score moments

EntropyRevision cor:score-localized strengthens the localized estimates in
Bamler arXiv:2008.07093v3 Proposition 4.2. Positive-mass bounds use the exact
Gaussian quantile tail and the sharp directional-to-vector Gamma factor.
The all-mass bounds use explicit uniform constants and handle zero restricted
measure before any inverse CDF. Heat-kernel existence and pseudolocality remain
separate; the same explicit kernel is retained throughout.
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


private theorem score_time_scale_rpow {τ : ℝ} (hτ : 0 < τ) (p : ℝ) :
    τ^(p/2) * (1/Real.sqrt (2*τ))^p = (2 : ℝ)^(-p/2) := by
  have hd : 0 < Real.sqrt (2*τ) := Real.sqrt_pos.mpr (by linarith)
  rw [one_div, Real.inv_rpow hd.le, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by linarith : 0 ≤ 2*τ),
    show (1/2 : ℝ)*p = p/2 by ring,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hτ.le,
    show -p/2 = -(p/2) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  have h₁ := Real.rpow_pos_of_pos hτ (p/2)
  have h₂ := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (p/2)
  field_simp
private theorem two_mul_rpow_neg_half (p : ℝ) :
    (2 : ℝ) * (2 : ℝ)^(-p/2) = (2 : ℝ)^(1-p/2) := by
  rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one,
    show -p/2 = -(p/2) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  rfl

/-- Conditional sharp localized score moment with the full tangent-norm factor.
For nonmeasurable A its mass is outer mass, using Mathlib's restriction construction. -/
theorem setIntegral_abs_rpow_kernelScore_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x : M) (v : TangentSpace I x) {p : ℝ} (hp : 1 ≤ p)
    (A : Set M) (ha : 0 < (conjugateKernelMeasure g K t x s).real A) :
    (t-s)^(p/2) *
      (∫ y in A, |kernelScore K t s x v y|^p ∂conjugateKernelMeasure g K t x s) ≤
      (Real.sqrt ((g t).inner x v v))^p * (2 : ℝ)^(1-p/2) *
        ∫ r in Ioi (gaussianQuantile 0 1 (1-(conjugateKernelMeasure g K t x s).real A/2)),
          r^p * gaussianPDFReal 0 1 r := by
  by_cases hv : v = 0
  · subst v
    have hz (y : M) : kernelScore K t s x (0 : TangentSpace I x) y = 0 :=
      map_zero (mfderiv I 𝓘(ℝ,ℝ) (fun z => Real.log (K z t y s)) x)
    simp only [hz,abs_zero,Real.zero_rpow (by linarith : p ≠ 0),integral_zero,mul_zero]
    simp [Real.zero_rpow (by linarith : p ≠ 0)]
  let μ := conjugateKernelMeasure g K t x s
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  have hc := (kernelScore_contMDiff hK has hst htb x v).continuous
  have hi : Integrable (kernelScore K t s x v) μ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hτ : 0 < t-s := sub_pos.mpr hst
  have hd : 0 < Real.sqrt (2*(t-s)) := Real.sqrt_pos.mpr (by linarith)
  have hvpos : 0 < Real.sqrt ((g t).inner x v v) := Real.sqrt_pos.mpr ((g t).pos x v hv)
  have hs := localized_abs_rpow_le_gaussian_tail_of_set_bound hc.measurable hi
    (kernelScore_centered hK has hst htb x v) (div_pos hvpos hd) (fun S hS => by
      have hb := (le_abs_self _).trans
        (abs_integral_kernelScore_set_le hK hg has hst htb hSR x v hS)
      simpa only [μ,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using hb) hp A ha
  have he : (t-s)^(p/2) * (Real.sqrt ((g t).inner x v v) /
      Real.sqrt (2*(t-s)))^p * 2 =
        (Real.sqrt ((g t).inner x v v))^p * (2 : ℝ)^(1-p/2) := by
    rw [Real.div_rpow hvpos.le hd.le]
    calc
      _ = (Real.sqrt ((g t).inner x v v))^p *
          ((t-s)^(p/2) * (1/Real.sqrt (2*(t-s)))^p) * 2 := by
        rw [one_div, Real.inv_rpow hd.le]
        ring
      _ = (Real.sqrt ((g t).inner x v v))^p * (2 * (2 : ℝ)^(-p/2)) := by
        rw [score_time_scale_rpow hτ p]
        ring
      _ = _ := by rw [two_mul_rpow_neg_half p]
  calc
    _ ≤ (t-s)^(p/2) * (2 * (Real.sqrt ((g t).inner x v v) /
        Real.sqrt (2*(t-s)))^p *
        ∫ r in Ioi (gaussianQuantile 0 1 (1-μ.real A/2)),
          r^p * gaussianPDFReal 0 1 r) :=
      mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hτ.le _)
    _ = ((t-s)^(p/2) * (Real.sqrt ((g t).inner x v v) /
          Real.sqrt (2*(t-s)))^p * 2) *
        ∫ r in Ioi (gaussianQuantile 0 1 (1-μ.real A/2)),
          r^p * gaussianPDFReal 0 1 r := by ring
    _ = _ := by rw [he]

/-- The exact unit-direction localized moment bound from cor:score-localized.
The same supplied heat kernel defines the score and conjugate probability measure. -/
theorem setIntegral_abs_rpow_kernelScore_le_of_unit
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x : M) (v : TangentSpace I x) (hv : (g t).inner x v v = 1)
    {p : ℝ} (hp : 1 ≤ p) (A : Set M)
    (ha : 0 < (conjugateKernelMeasure g K t x s).real A) :
    (t-s)^(p/2) *
      (∫ y in A, |kernelScore K t s x v y|^p ∂conjugateKernelMeasure g K t x s) ≤
      (2 : ℝ)^(1-p/2) *
        ∫ r in Ioi (gaussianQuantile 0 1 (1-(conjugateKernelMeasure g K t x s).real A/2)),
          r^p * gaussianPDFReal 0 1 r := by
  simpa only [hv,Real.sqrt_one,Real.one_rpow,one_mul] using
    setIntegral_abs_rpow_kernelScore_le hK hg has hst htb hSR x v hp A ha

/-- Conditional sharp localized moment of the actual logarithmic gradient.
The final Gamma ratio equals the reciprocal spherical moment c(n,p), also in dimension one. -/
theorem setIntegral_rpow_kernelLogGradient_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (hn : 0 < Module.finrank ℝ E) (x : M) {p : ℝ} (hp : 1 ≤ p)
    (A : Set M) (ha : 0 < (conjugateKernelMeasure g K t x s).real A) :
    (t-s)^(p/2) *
      (∫ y in A, (Real.sqrt ((g t).inner x
        (gradientFun (g t) (fun z => Real.log (K z t y s)) x)
        (gradientFun (g t) (fun z => Real.log (K z t y s)) x))) ^ p
        ∂conjugateKernelMeasure g K t x s) ≤
      (2 : ℝ)^(1-p/2) *
        (∫ r in Ioi (gaussianQuantile 0 1 (1-(conjugateKernelMeasure g K t x s).real A/2)),
          r^p * gaussianPDFReal 0 1 r) *
        (Real.sqrt Real.pi * Real.Gamma (((Module.finrank ℝ E : ℝ)+p)/2) /
          (Real.Gamma ((p+1)/2) * Real.Gamma ((Module.finrank ℝ E : ℝ)/2))) := by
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
  have hτp : 0 < (t-s)^(p/2) := Real.rpow_pos_of_pos hτ _
  let B := (2 : ℝ)^(1-p/2) *
    ∫ r in Ioi (gaussianQuantile 0 1 (1-μ.real A/2)), r^p * gaussianPDFReal 0 1 r
  have hdir (z : EuclideanSpace ℝ J) :
      (∫ y in A, |inner ℝ (Q y) z|^p ∂μ) ≤ (B/(t-s)^(p/2)) * ‖z‖^p := by
    have hs := setIntegral_abs_rpow_kernelScore_le hK hg has hst htb hSR x (F z) hp A ha
    rw [metricEuclideanFrame_sqrt] at hs
    simp_rw [hpair]
    calc
      _ ≤ (‖z‖^p * B)/(t-s)^(p/2) := by
        apply (le_div_iff₀ hτp).mpr
        simpa only [B,μ,mul_assoc,mul_comm,mul_left_comm] using hs
      _ = _ := by ring
  have hv := integral_norm_rpow_le_of_directional_moments hQ.measurable
    (by linarith : 0 < p) hi.integrableOn hdir
  have hnorm (y : M) : ‖Q y‖ =
      Real.sqrt ((g t).inner x
        (gradientFun (g t) (fun z => Real.log (K z t y s)) x)
        (gradientFun (g t) (fun z => Real.log (K z t y s)) x)) :=
    metricEuclideanFrame_symm_norm (g t) x _
  simp only [J,Fintype.card_fin] at hv
  simp_rw [hnorm] at hv
  calc
    _ ≤ (t-s)^(p/2) * ((B/(t-s)^(p/2)) *
        (Real.sqrt Real.pi * Real.Gamma (((Module.finrank ℝ E : ℝ)+p)/2) /
          (Real.Gamma ((p+1)/2) * Real.Gamma ((Module.finrank ℝ E : ℝ)/2)))) :=
      mul_le_mul_of_nonneg_left hv hτp.le
    _ = _ := by dsimp only [B,μ]; field_simp

/-- Uniform localized directional mass-logarithm bound for every set, including zero mass.
For unit directions its explicit constant depends only on the real exponent. -/
theorem setIntegral_abs_rpow_kernelScore_le_mass_log
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x : M) (v : TangentSpace I x) {p : ℝ} (hp : 1 ≤ p) (A : Set M) :
    (t-s)^(p/2) *
      (∫ y in A, |kernelScore K t s x v y|^p ∂conjugateKernelMeasure g K t x s) ≤
      (Real.sqrt ((g t).inner x v v))^p * (2 : ℝ)^(-p/2) *
        gaussianLocalizedMomentConstant p *
        (conjugateKernelMeasure g K t x s).real A *
        (Real.log (2/(conjugateKernelMeasure g K t x s).real A))^(p/2) := by
  let μ := conjugateKernelMeasure g K t x s
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  by_cases ha : μ.real A = 0
  · have hz : μ A = 0 := (measureReal_eq_zero_iff (by finiteness)).mp ha
    have hr : μ.restrict A = 0 := Measure.restrict_eq_zero.mpr hz
    change (t-s)^(p/2) * (∫ y, |kernelScore K t s x v y|^p ∂μ.restrict A) ≤
      (Real.sqrt ((g t).inner x v v))^p * (2 : ℝ)^(-p/2) *
        gaussianLocalizedMomentConstant p * μ.real A * (Real.log (2/μ.real A))^(p/2)
    simp [hr,ha]
  · have ha0 : 0 < μ.real A := lt_of_le_of_ne measureReal_nonneg (Ne.symm ha)
    have hs := setIntegral_abs_rpow_kernelScore_le hK hg has hst htb hSR x v hp A ha0
    have ht := gaussian_quantile_tail_moment_le_mass_log hp ha0 (measureReal_le_one (μ := μ))
    calc
      _ ≤ (Real.sqrt ((g t).inner x v v))^p * (2 : ℝ)^(1-p/2) *
          ∫ r in Ioi (gaussianQuantile 0 1 (1-μ.real A/2)),
            r^p * gaussianPDFReal 0 1 r := hs
      _ = ((Real.sqrt ((g t).inner x v v))^p * (2 : ℝ)^(-p/2)) *
          (2 * ∫ r in Ioi (gaussianQuantile 0 1 (1-μ.real A/2)),
            r^p * gaussianPDFReal 0 1 r) := by rw [← two_mul_rpow_neg_half p]; ring
      _ ≤ ((Real.sqrt ((g t).inner x v v))^p * (2 : ℝ)^(-p/2)) *
          (gaussianLocalizedMomentConstant p * μ.real A *
            (Real.log (2/μ.real A))^(p/2)) := by
        apply mul_le_mul_of_nonneg_left ht
        positivity
      _ = _ := by dsimp only [μ]; ring

/-- Uniform localized vector mass-logarithm bound for every set, including zero mass.
The displayed positive coefficient depends only on dimension and the real exponent. -/
theorem setIntegral_rpow_kernelLogGradient_le_mass_log
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (hn : 0 < Module.finrank ℝ E) (x : M) {p : ℝ} (hp : 1 ≤ p) (A : Set M) :
    (t-s)^(p/2) *
      (∫ y in A, (Real.sqrt ((g t).inner x
        (gradientFun (g t) (fun z => Real.log (K z t y s)) x)
        (gradientFun (g t) (fun z => Real.log (K z t y s)) x))) ^ p
        ∂conjugateKernelMeasure g K t x s) ≤
      ((2 : ℝ)^(-p/2) * gaussianLocalizedMomentConstant p *
        (Real.sqrt Real.pi * Real.Gamma (((Module.finrank ℝ E : ℝ)+p)/2) /
          (Real.Gamma ((p+1)/2) * Real.Gamma ((Module.finrank ℝ E : ℝ)/2)))) *
        (conjugateKernelMeasure g K t x s).real A *
        (Real.log (2/(conjugateKernelMeasure g K t x s).real A))^(p/2) := by
  let μ := conjugateKernelMeasure g K t x s
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  let C := Real.sqrt Real.pi * Real.Gamma (((Module.finrank ℝ E : ℝ)+p)/2) /
    (Real.Gamma ((p+1)/2) * Real.Gamma ((Module.finrank ℝ E : ℝ)/2))
  have hn0 : 0 < (Module.finrank ℝ E : ℝ) := by exact_mod_cast hn
  have hC : 0 ≤ C := div_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) (Real.Gamma_pos_of_pos (by linarith)).le)
    (mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
      (Real.Gamma_pos_of_pos (by linarith)).le)
  by_cases ha : μ.real A = 0
  · have hz : μ A = 0 := (measureReal_eq_zero_iff (by finiteness)).mp ha
    have hr : μ.restrict A = 0 := Measure.restrict_eq_zero.mpr hz
    change (t-s)^(p/2) *
      (∫ y, (Real.sqrt ((g t).inner x
        (gradientFun (g t) (fun z => Real.log (K z t y s)) x)
        (gradientFun (g t) (fun z => Real.log (K z t y s)) x))) ^ p ∂μ.restrict A) ≤
      ((2 : ℝ)^(-p/2) * gaussianLocalizedMomentConstant p * C) *
        μ.real A * (Real.log (2/μ.real A))^(p/2)
    simp [hr,ha]
  · have ha0 : 0 < μ.real A := lt_of_le_of_ne measureReal_nonneg (Ne.symm ha)
    have hs := setIntegral_rpow_kernelLogGradient_le hK hg has hst htb hSR hn x hp A ha0
    have ht := gaussian_quantile_tail_moment_le_mass_log hp ha0 (measureReal_le_one (μ := μ))
    calc
      _ ≤ (2 : ℝ)^(1-p/2) *
          (∫ r in Ioi (gaussianQuantile 0 1 (1-μ.real A/2)),
            r^p * gaussianPDFReal 0 1 r) * C := hs
      _ = ((2 : ℝ)^(-p/2) * C) *
          (2 * ∫ r in Ioi (gaussianQuantile 0 1 (1-μ.real A/2)),
            r^p * gaussianPDFReal 0 1 r) := by rw [← two_mul_rpow_neg_half p]; ring
      _ ≤ ((2 : ℝ)^(-p/2) * C) * (gaussianLocalizedMomentConstant p * μ.real A *
          (Real.log (2/μ.real A))^(p/2)) :=
        mul_le_mul_of_nonneg_left ht (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hC)
      _ = _ := by dsimp only [μ,C]; ring

end RicciFlow.Bamler.Score
