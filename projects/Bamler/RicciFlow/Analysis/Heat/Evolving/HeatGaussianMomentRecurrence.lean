/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HeatPowerEnergy
import RicciFlow.MeasureTheory.Integral.SqrtProducts
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity
import RicciFlow.Analysis.Parabolic.WithinHeatResidual
import RicciFlow.Analysis.Parabolic.HeatNaturalPower
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Gaussian moment error recurrence for actual heat solutions

This is the exact recurrence behind the induction for `eq_yi_2m_bound`
in Bamler III, arXiv:2009.03243v2, `Prop_properties_splitting_map`.
It uses the actual conjugate kernel and the signed original heat solution.
It does not by itself bound the moment error or impose unit radius.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Parabolic RicciFlow.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private lemma gaussian_coefficient_step (m : ℕ) :
    (Nat.factorial (2 * (m + 1)) : ℝ) / (Nat.factorial (m + 1) : ℝ) * (m + 1) =
      (2 * m + 2 : ℝ) * (2 * m + 1) * (Nat.factorial (2 * m) : ℝ) / (Nat.factorial m : ℝ) := by
  have hm : (Nat.factorial m : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
  have he : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
  rw [he, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- Exact derivative of the next Gaussian even-moment error. The first
error is the preceding moment error and the second is the actual gradient
energy defect, with the original signed coordinate and kernel preserved. -/
theorem conjugate_heat_gaussian_moment_error_hasDerivAt
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d t T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hdT : d ≤ T) (hTb : T ≤ b) (ht : t ∈ Ioo s d)
    (p : M) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Ioo s d ×ˢ univ))
    (hheat : ∀ x, HasDerivAt (fun r => u r x) (sliceLaplacian g t (u t) x) t)
    (m : ℕ) :
    HasDerivAt (fun r => (∫ x, u r x ^ (2 * (m + 1))
      ∂conjugateKernelMeasure g K T p r) -
      (Nat.factorial (2 * (m + 1)) : ℝ) / (Nat.factorial (m + 1) : ℝ) * (T - r) ^ (m + 1))
      (-(2 * m + 2 : ℝ) * (2 * m + 1) *
        ((∫ x, u t x ^ (2 * m) ∂conjugateKernelMeasure g K T p t) -
          (Nat.factorial (2 * m) : ℝ) / (Nat.factorial m : ℝ) * (T - t) ^ m +
          ∫ x, u t x ^ (2 * m) * (normGradSqFun (g t) (u t) x - 1)
            ∂conjugateKernelMeasure g K T p t)) t := by
  have htime : Ioo s d ⊆ Icc a b := fun q hq =>
    ⟨has.trans hq.1.le, hq.2.le.trans (hdT.trans hTb)⟩
  have hQ : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (fun q => normGradSqFun (g q) (u q))) (Ioo s d ×ˢ univ) :=
    contMDiffOn_gradient_energy_of_joint_metric_within_normed g
    (hg.contMDiffOn.mono (prod_mono htime Subset.rfl)) hu
  have hc := continuousOn_univ.mp (hu.continuousOn.uncurry_left t ht)
  have hQc := continuousOn_univ.mp (hQ.continuousOn.uncurry_left t ht)
  let ν := conjugateKernelMeasure g K T p t
  let : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate
    (has.trans ht.1.le) (ht.2.le.trans hdT) hTb p
  have hi : Integrable (fun x => u t x ^ (2 * m)) ν :=
    (hc.pow _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdi : Integrable (fun x => u t x ^ (2 * m) *
      (normGradSqFun (g t) (u t) x - 1)) ν :=
    ((hc.pow _).mul (hQc.sub continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he : (∫ x, u t x ^ (2 * m) * normGradSqFun (g t) (u t) x ∂ν) =
      (∫ x, u t x ^ (2 * m) ∂ν) +
      ∫ x, u t x ^ (2 * m) * (normGradSqFun (g t) (u t) x - 1) ∂ν := by
    rw [← integral_add hi hdi]
    apply integral_congr_ae
    filter_upwards with x
    ring
  have hd := conjugate_heat_pow_add_two_hasDerivAt hK hg has hdT hTb ht p u hu hheat (2 * m)
  have hpoly := (((hasDerivAt_const t T).sub (hasDerivAt_id t)).pow (m + 1)).const_mul
    ((Nat.factorial (2 * (m + 1)) : ℝ) / (Nat.factorial (m + 1) : ℝ))
  have hres := hd.sub hpoly
  have hexp : 2 * m + 2 = 2 * (m + 1) := by omega
  simp only [hexp] at hres
  apply hres.congr_deriv
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel,
    zero_sub, mul_neg, mul_one]
  rw [show (∫ x, u t x ^ (2 * m) * normGradSqFun (g t) (u t) x
    ∂conjugateKernelMeasure g K T p t) = _ from he]
  have hcoef := gaussian_coefficient_step m
  dsimp only [ν, Pi.sub_apply, id_eq]
  rw [← mul_assoc ((Nat.factorial (2 * (m + 1)) : ℝ) /
    (Nat.factorial (m + 1) : ℝ)) (m + 1) ((T - t) ^ m), hcoef]
  ring

/-- Exact closed-band induction recurrence for Gaussian even-moment errors.
Both endpoints, including a terminal Dirac measure and coincident times,
are included; no extension or endpoint heat equation is assumed. -/
theorem conjugate_heat_gaussian_moment_error_recurrence
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d ≤ T) (hTb : T ≤ b)
    (p : M) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (hheat : ∀ t ∈ Ioo s d, ∀ x, HasDerivAt (fun r => u r x)
      (sliceLaplacian g t (u t) x) t) (m : ℕ) :
    (∫ x, u s x ^ (2 * (m + 1)) ∂conjugateKernelMeasure g K T p s) -
      (Nat.factorial (2 * (m + 1)) : ℝ) / (Nat.factorial (m + 1) : ℝ) * (T - s) ^ (m + 1) =
    ((∫ x, u d x ^ (2 * (m + 1)) ∂conjugateKernelMeasure g K T p d) -
      (Nat.factorial (2 * (m + 1)) : ℝ) / (Nat.factorial (m + 1) : ℝ) * (T - d) ^ (m + 1)) +
      (2 * m + 2 : ℝ) * (2 * m + 1) * (∫ t in s..d,
        (∫ x, u t x ^ (2 * m) ∂conjugateKernelMeasure g K T p t) -
          (Nat.factorial (2 * m) : ℝ) / (Nat.factorial m : ℝ) * (T - t) ^ m +
        ∫ x, u t x ^ (2 * m) * (normGradSqFun (g t) (u t) x - 1)
          ∂conjugateKernelMeasure g K T p t) := by
  rcases hsd.eq_or_lt with rfl | hsd'
  · simp only [intervalIntegral.integral_same, mul_zero, add_zero]
  let ν := fun t => conjugateKernelMeasure g K T p t
  let F := fun t => (∫ x, u t x ^ (2 * (m + 1)) ∂ν t) -
    (Nat.factorial (2 * (m + 1)) : ℝ) / (Nat.factorial (m + 1) : ℝ) * (T - t) ^ (m + 1)
  let A := fun t => (∫ x, u t x ^ (2 * m) ∂ν t) -
    (Nat.factorial (2 * m) : ℝ) / (Nat.factorial m : ℝ) * (T - t) ^ m +
    ∫ x, u t x ^ (2 * m) * (normGradSqFun (g t) (u t) x - 1) ∂ν t
  let C := (2 * m + 2 : ℝ) * (2 * m + 1)
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT⟩
  have haT := has.trans_lt (hsd'.trans_le hdT)
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hQ : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (fun q => normGradSqFun (g q) (u q))) (Icc s d ×ˢ univ) :=
    contMDiffOn_gradient_energy_of_joint_metric_within_normed g hmetric hu
  have hDc : ContinuousOn (Function.uncurry (fun t x => u t x ^ (2 * m) *
      (normGradSqFun (g t) (u t) x - 1))) (Icc s d ×ˢ univ) :=
    (hu.continuousOn.pow _).mul (hQ.continuousOn.sub continuousOn_const)
  have hFc : ContinuousOn F (Icc s d) :=
    (hK.continuousOn_conjugate_moving_integral hg haT hTb p htime _
      (hu.continuousOn.pow _)).sub
      (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow _))
  have hAc : ContinuousOn A (Icc s d) :=
    ((hK.continuousOn_conjugate_moving_integral hg haT hTb p htime _
      (hu.continuousOn.pow _)).sub
      (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow _))).add
      (hK.continuousOn_conjugate_moving_integral hg haT hTb p htime _ hDc)
  have hFd (t : ℝ) (ht : t ∈ Ioo s d) : HasDerivAt F (-C * A t) t := by
    simpa only [F, A, C, ν, neg_mul] using
      conjugate_heat_gaussian_moment_error_hasDerivAt hK hg has hdT hTb ht p u
        (hu.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)) (hheat t ht) m
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hsd hFc hFd
    ((hAc.intervalIntegrable_of_Icc (μ := volume) hsd).const_mul (-C))
  rw [intervalIntegral.integral_const_mul] at hFTC
  change F s = F d + C * (∫ t in s..d, A t)
  linarith only [hFTC]

/-- Cauchy--Schwarz turns the exact derivative into the induction estimate:
the preceding Gaussian error plus the square root of the diagonal Gram
second moment times the square root of the coordinate fourth moment. -/
theorem conjugate_heat_gaussian_moment_error_deriv_abs_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d t T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hdT : d ≤ T) (hTb : T ≤ b) (ht : t ∈ Ioo s d)
    (p : M) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Ioo s d ×ˢ univ))
    (hheat : ∀ x, HasDerivAt (fun r => u r x) (sliceLaplacian g t (u t) x) t)
    (m : ℕ) :
    |deriv (fun r => (∫ x, u r x ^ (2 * (m + 1))
      ∂conjugateKernelMeasure g K T p r) -
      (Nat.factorial (2 * (m + 1)) : ℝ) / (Nat.factorial (m + 1) : ℝ) *
        (T - r) ^ (m + 1)) t| ≤
      (2 * m + 2 : ℝ) * (2 * m + 1) *
        (|(∫ x, u t x ^ (2 * m) ∂conjugateKernelMeasure g K T p t) -
          (Nat.factorial (2 * m) : ℝ) / (Nat.factorial m : ℝ) * (T - t) ^ m| +
        Real.sqrt (∫ x, (normGradSqFun (g t) (u t) x - 1) ^ 2
          ∂conjugateKernelMeasure g K T p t) *
        Real.sqrt (∫ x, u t x ^ (4 * m) ∂conjugateKernelMeasure g K T p t)) := by
  let ν := conjugateKernelMeasure g K T p t
  let : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate
    (has.trans ht.1.le) (ht.2.le.trans hdT) hTb p
  have htime : Ioo s d ⊆ Icc a b := fun q hq =>
    ⟨has.trans hq.1.le, hq.2.le.trans (hdT.trans hTb)⟩
  have hQ : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (fun q => normGradSqFun (g q) (u q))) (Ioo s d ×ˢ univ) :=
    contMDiffOn_gradient_energy_of_joint_metric_within_normed g
      (hg.contMDiffOn.mono (prod_mono htime Subset.rfl)) hu
  have hc := continuousOn_univ.mp (hu.continuousOn.uncurry_left t ht)
  have hQc := continuousOn_univ.mp (hQ.continuousOn.uncurry_left t ht)
  have hi : Integrable (fun x => (u t x ^ (2 * m)) ^ 2) ν :=
    ((hc.pow _).pow _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdi : Integrable (fun x => (normGradSqFun (g t) (u t) x - 1) ^ 2) ν :=
    ((hQc.sub continuous_const).pow _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hcs := integral_sqrt_mul_sqrt_le hi hdi (fun x => sq_nonneg _) (fun x => sq_nonneg _)
  simp only [Real.sqrt_sq_eq_abs] at hcs
  have hpow (x : M) : (u t x ^ (2 * m)) ^ 2 = u t x ^ (4 * m) := by
    rw [← pow_mul]
    congr 1
    omega
  simp_rw [hpow] at hcs
  have hb : |∫ x, u t x ^ (2 * m) * (normGradSqFun (g t) (u t) x - 1) ∂ν| ≤
      Real.sqrt (∫ x, (normGradSqFun (g t) (u t) x - 1) ^ 2 ∂ν) *
      Real.sqrt (∫ x, u t x ^ (4 * m) ∂ν) := by
    apply abs_integral_le_integral_abs.trans
    simpa only [abs_mul, mul_comm] using hcs
  rw [(conjugate_heat_gaussian_moment_error_hasDerivAt
    hK hg has hdT hTb ht p u hu hheat m).deriv]
  rw [neg_mul, abs_mul, abs_neg, abs_of_nonneg
    (show 0 ≤ (2 * m + 2 : ℝ) * (2 * m + 1) by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (abs_add_le _ _).trans (add_le_add le_rfl hb)

end RicciFlow.Analysis.Heat.Evolving
