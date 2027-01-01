/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeightedCurvatureIntegral
import RicciFlow.Bamler.Structure.WeightedGradientTerms
import RicciFlow.Bamler.Entropy.PointedGradientEnergy

/-! # The integrated improved weighted L2 estimate, on an enlarged time band -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Calculus
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

/-- Dimension/entropy constant for the first improved weighted L2 estimate. -/
def improvedL2TimeConstant (n : ℕ) (Y : ℝ) : ℝ :=
  (8 * (n : ℝ) + 33) * weightedCurvatureTimeConstant n Y + 6 * Real.exp (11 * n)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The enlarged-band improved energy is time-integrable and satisfies
the logarithmic bound, so consumers can restrict it to smaller bands. -/
theorem improved_weighted_energy_integrable_and_le_log
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b T r θ α Y : ℝ} (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (ha : a ≤ T - 2 * r ^ 2) (hr : 0 < r) (hTb : T ≤ b)
    (hθ : θ ∈ Ioc (0 : ℝ) (1 / 2)) (p : M)
    (hα : α ∈ Icc (0 : ℝ) (1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2))))
    (hN : -Y ≤ pointedNashEntropy S.base.metric K (T - 2 * r ^ 2) T p) :
    IntervalIntegrable (fun t =>
      let f := kernelPotential S.base.metric K t T p
      let q := normGradSqFun (S.base.metric t) f
      ∫ x, ((T - t) * normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x) +
        (T - t) * normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) f x) +
        q x + (T - t) * (q x) ^ 2 + (1 / (T - t)) * Real.exp (α * f x) + 1 / (T - t)) *
        Real.exp (2 * α * f x) ∂conjugateKernelMeasure S.base.metric K T p t)
      volume (T - (11 / 10) * r ^ 2) (T - θ * r ^ 2) ∧
    (∫ t in (T - (11 / 10) * r ^ 2)..(T - θ * r ^ 2),
      let f := kernelPotential S.base.metric K t T p
      let q := normGradSqFun (S.base.metric t) f
      ∫ x, ((T - t) * normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x) +
        (T - t) * normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) f x) +
        q x + (T - t) * (q x) ^ 2 + (1 / (T - t)) * Real.exp (α * f x) + 1 / (T - t)) *
        Real.exp (2 * α * f x) ∂conjugateKernelMeasure S.base.metric K T p t) ≤
      improvedL2TimeConstant (Module.finrank ℝ E) Y * |Real.log θ| := by
  let n : ℝ := Module.finrank ℝ E
  let s := T - (11 / 10 : ℝ) * r ^ 2
  let d := T - θ * r ^ 2
  let τ := fun t => T - t
  let f := fun t => kernelPotential S.base.metric K t T p
  let q := fun t => normGradSqFun (S.base.metric t) (f t)
  let Hsq := fun t x => normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (f t) x)
  let Asq := fun t x => normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x)
  let e := fun t x => Real.exp (2 * α * f t x)
  let ν := fun t => conjugateKernelMeasure S.base.metric K T p t
  let G := fun t => ∫ x, e t x * (Hsq t x + Asq t x) ∂ν t
  let V := fun t => ∫ x, (q t x + τ t * (q t x) ^ 2 + (1 / τ t) * Real.exp (α * f t x) +
    1 / τ t) * e t x ∂ν t
  let F := fun t => ∫ x, (τ t * Asq t x + τ t * Hsq t x + q t x + τ t * (q t x) ^ 2 +
    (1 / τ t) * Real.exp (α * f t x) + 1 / τ t) * e t x ∂ν t
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have has : a < s := by dsimp only [s]; linarith only [ha, hr2]
  have hdT : d < T := by dsimp only [d]; linarith only [mul_pos hθ.1 hr2]
  have hsd : s < d := by
    have hh := mul_le_mul_of_nonneg_right hθ.2 hr2.le
    dsimp only [s, d]
    linarith only [hh, hr2]
  have htime (t : ℝ) (ht : t ∈ Icc s d) : t ∈ Ioo a T :=
    ⟨has.trans_le ht.1, ht.2.trans_lt hdT⟩
  have hinner (t : ℝ) (ht : t ∈ Icc s d) : t ∈ Ico (T - (19 / 10) * r ^ 2) T := by
    refine ⟨?_, (htime t ht).2⟩
    dsimp only [s] at ht
    linarith only [ht.1, hr2]
  have hτ (t : ℝ) (ht : t ∈ Icc s d) : 0 < τ t := sub_pos.mpr (htime t ht).2
  have hf (t : ℝ) (ht : t ∈ Icc s d) : ContMDiff I 𝓘(ℝ) ∞ (f t) :=
    kernelPotential_contMDiff hK (htime t ht).1.le (htime t ht).2 hTb p
  have hH (t : ℝ) (ht : t ∈ Icc s d) : Continuous (Hsq t) :=
    (normSq_hessTensorAt_contMDiff (S.base.metric t) (hf t ht)).continuous
  have hA (t : ℝ) : Continuous (Asq t) := by
    simpa only [Asq, metricRicci_apply] using
      (Tensor.RSTensor.normSq0S_smooth (S.base.metric t) (metricRicci (S.base.metric t))).continuous
  have he (t : ℝ) (ht : t ∈ Icc s d) : Continuous (e t) :=
    Real.continuous_exp.comp (continuous_const.mul (hf t ht).continuous)
  have hi (t : ℝ) (ht : t ∈ Icc s d) {φ : M → ℝ} (hc : Continuous φ) : Integrable φ (ν t) := by
    let : IsProbabilityMeasure (ν t) :=
      hK.isProbabilityMeasure_conjugate (htime t ht).1.le (htime t ht).2.le hTb p
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsplit (t : ℝ) (ht : t ∈ Icc s d) : F t = τ t * G t + V t := by
    have hq : Continuous (q t) := (normGradSqFun_contMDiff (S.base.metric t) (hf t ht)).continuous
    have hex : Continuous (fun x => Real.exp (α * f t x)) :=
      Real.continuous_exp.comp (continuous_const.mul (hf t ht).continuous)
    have hiG := hi t ht ((he t ht).mul ((hH t ht).add (hA t)))
    have hiV : Integrable (fun x =>
        (q t x + τ t * (q t x) ^ 2 + (1 / τ t) * Real.exp (α * f t x) + 1 / τ t) *
          e t x) (ν t) :=
      hi t ht ((((hq.add (continuous_const.mul (hq.pow 2))).add
        (continuous_const.mul hex)).add continuous_const).mul (he t ht))
    calc
      F t = ∫ x, τ t * (e t x * (Hsq t x + Asq t x)) +
          (q t x + τ t * (q t x) ^ 2 + (1 / τ t) * Real.exp (α * f t x) + 1 / τ t) *
            e t x ∂ν t := by
        apply integral_congr_ae
        filter_upwards with x
        ring
      _ = τ t * G t + V t := by
        erw [integral_add (hiG.const_mul (τ t)) hiV, integral_const_mul]
        rfl
  have hGc : ContinuousOn G (Icc s d) :=
    integral_exp_kernelPotential_curvature_continuousOn S hS hK hg has.le hsd hdT hTb
      (fun t ht => hcarrier ⟨(htime t ht).1.le, (htime t ht).2.le⟩) p (2 * α)
  have hVc : ContinuousOn V (Icc s d) :=
    integral_exp_kernelPotential_gradient_terms_continuousOn hK hg has.le hsd hdT hTb p α
  have hτc : ContinuousOn τ (Icc s d) := continuousOn_const.sub continuousOn_id
  have hFc : ContinuousOn F (Icc s d) := ((hτc.mul hGc).add hVc).congr hsplit
  have hinvc : ContinuousOn (fun t => 1 / τ t) (Icc s d) :=
    continuousOn_const.div hτc (fun t ht => (hτ t ht).ne')
  have haα : 0 ≤ α := hα.1
  have hsmall : α * (5120 * (n + 2)) ≤ 1 := (le_div_iff₀ (by positivity)).mp hα.2
  have hα8 : α ≤ 1 / 8 := by nlinarith only [hsmall, mul_nonneg hn haα]
  have hα2 : 2 * α ∈ Icc (0 : ℝ) (1 / (2560 * (n + 2))) := by
    refine ⟨by positivity, (le_div_iff₀ (by positivity)).mpr ?_⟩
    nlinarith only [hsmall]
  have hbound (t : ℝ) (ht : t ∈ Icc s d) :
      F t ≤ (8 * n + 33) * (τ t * G t) + 3 * Real.exp (11 * n) * (1 / τ t) := by
    have hv := integral_exp_kernelPotential_gradient_terms_le S hS hflow hcarrier hg hK
      ha hr hTb (hinner t ht) p ⟨haα, hα8⟩
    have hHG : (∫ x, e t x * Hsq t x ∂ν t) ≤ G t := by
      apply integral_mono (hi t ht ((he t ht).mul (hH t ht)))
        (hi t ht ((he t ht).mul ((hH t ht).add (hA t))))
      intro x
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (normSq0S_nonneg _ _ _ _))
        (Real.exp_pos _).le
    have hm := mul_le_mul_of_nonneg_left hHG
      (show 0 ≤ 8 * (n + 4) * τ t by have htau := hτ t ht; positivity)
    change V t ≤ 8 * (n + 4) * τ t * (∫ x, e t x * Hsq t x ∂ν t) +
      3 * Real.exp (11 * n) / τ t at hv
    rw [hsplit t ht]
    simp only [div_eq_mul_inv] at hv ⊢
    nlinarith only [hv, hm]
  have hmajor : ContinuousOn (fun t =>
      (8 * n + 33) * (τ t * G t) + 3 * Real.exp (11 * n) * (1 / τ t)) (Icc s d) :=
    (continuousOn_const.mul (hτc.mul hGc)).add (continuousOn_const.mul hinvc)
  have hb := intervalIntegral.integral_mono_on (μ := volume) hsd.le
    (hFc.intervalIntegrable_of_Icc hsd.le) (hmajor.intervalIntegrable_of_Icc hsd.le) hbound
  erw [intervalIntegral.integral_add (μ := volume)
      (((hτc.mul hGc).intervalIntegrable_of_Icc hsd.le).const_mul (8 * n + 33))
      ((hinvc.intervalIntegrable_of_Icc hsd.le).const_mul (3 * Real.exp (11 * n))),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hb
  have hcurv := integral_exp_kernelPotential_curvature_le_log S hS hflow hcarrier hg hK
    ha hr hTb hθ p hα2 hN
  have hcurv' := mul_le_mul_of_nonneg_left hcurv (show 0 ≤ 8 * n + 33 by positivity)
  have hrecip := mul_le_mul_of_nonneg_left (integral_reciprocal_inner_time_le_log (T := T) hr hθ)
    (show 0 ≤ 3 * Real.exp (11 * n) by positivity)
  refine ⟨hFc.intervalIntegrable_of_Icc hsd.le, ?_⟩
  change (∫ t in s..d, F t) ≤ improvedL2TimeConstant (Module.finrank ℝ E) Y * |Real.log θ|
  unfold improvedL2TimeConstant
  change (∫ t in s..d, F t) ≤
    ((8 * n + 33) * weightedCurvatureTimeConstant (Module.finrank ℝ E) Y +
      6 * Real.exp (11 * n)) * |Real.log θ|
  simp only [Pi.mul_apply] at hb
  nlinarith only [hb, hcurv', hrecip]

/-- Bamler III `eq_improved_L2_bound_1`, with the enlarged lower endpoint
needed in its proof and an explicit dimension-only small-exponent threshold. -/
theorem integral_improved_weighted_energy_le_log
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b T r θ α Y : ℝ} (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (ha : a ≤ T - 2 * r ^ 2) (hr : 0 < r) (hTb : T ≤ b)
    (hθ : θ ∈ Ioc (0 : ℝ) (1 / 2)) (p : M)
    (hα : α ∈ Icc (0 : ℝ) (1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2))))
    (hN : -Y ≤ pointedNashEntropy S.base.metric K (T - 2 * r ^ 2) T p) :
    (∫ t in (T - (11 / 10) * r ^ 2)..(T - θ * r ^ 2),
      let f := kernelPotential S.base.metric K t T p
      let q := normGradSqFun (S.base.metric t) f
      ∫ x, ((T - t) * normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x) +
        (T - t) * normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) f x) +
        q x + (T - t) * (q x) ^ 2 + (1 / (T - t)) * Real.exp (α * f x) + 1 / (T - t)) *
        Real.exp (2 * α * f x) ∂conjugateKernelMeasure S.base.metric K T p t) ≤
      improvedL2TimeConstant (Module.finrank ℝ E) Y * |Real.log θ| :=
  (improved_weighted_energy_integrable_and_le_log S hS hflow hcarrier hg hK
    ha hr hTb hθ p hα hN).2

end RicciFlow.Bamler.Structure
