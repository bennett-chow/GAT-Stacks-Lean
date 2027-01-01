/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.SquaredPotentialDerivativeBound
import RicciFlow.Bamler.Entropy.SquaredPotentialMomentRegularity
import RicciFlow.Bamler.Entropy.PointedScalarSolitonRegularity
import RicciFlow.Analysis.Heat.Evolving.HeatResidualProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

/-! # Time variation of the actual squared-test potential moment -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The four integrated error budgets, gradient energy and signed potential
mean control variation from the left endpoint throughout the closed band.
All integrability and interior differentiability are derived. No endpoint
time derivative, Nash anchor or selfsimilarity assumption is needed. -/
theorem sq_kernelPotential_variation_le
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s d T η A B C D F : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b) (hη : 0 ≤ η)
    (p : M) (W : ℝ) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ)) :
    let g := S.family.metric
    let ν := fun t => conjugateKernelMeasure g K T p t
    let z := fun t x => kernelPotential g K t T p x - ((Module.finrank ℝ E : ℝ) / 2 + W)
    let q := fun t => normGradSqFun (g t) (u t)
    let Q := fun t => ∫ x, q t x ∂ν t
    let v := fun t x => deriv (fun r => u r x) t -
      laplacian (LeviCivita (g t)) (g t) (u t) x
    let Z := fun t => ∫ x, (T - t)⁻¹ * u t x ^ 2 * z t x ∂ν t
    (∀ t ∈ Ioo s d, |∫ x, z t x ∂ν t| ≤ η) →
    (∫ t in s..d, ∫ x, u t x ^ 2 *
      |perelmanDifferentialBracket (g t) (T - t) (kernelPotential g K t T p) x - W|
      ∂ν t) ≤ A →
    (∫ t in s..d, ∫ x, u t x ^ 2 * |kernelSolitonTrace g K t T p x| ∂ν t) ≤ B →
    (∫ t in s..d, ∫ x, |u t x * v t x| * |z t x| ∂ν t) ≤ C →
    (∫ t in s..d, ∫ x, |q t x - Q t| * |z t x| ∂ν t) ≤ D →
    (∫ t in s..d, Q t) ≤ F →
    ∀ t ∈ Icc s d, |Z t - Z s| ≤
      ((T - d)⁻¹) ^ 2 * (A + 2 * B) + 2 * (T - d)⁻¹ * (C + D + η * F) := by
  dsimp only
  intro hmean hA hB hC hD hF
  let g := S.family.metric
  let ν := fun t => conjugateKernelMeasure g K T p t
  let z := fun t x => kernelPotential g K t T p x - ((Module.finrank ℝ E : ℝ) / 2 + W)
  let q := fun t => normGradSqFun (g t) (u t)
  let Q := fun t => ∫ x, q t x ∂ν t
  let v := fun t x => deriv (fun r => u r x) t -
    laplacian (LeviCivita (g t)) (g t) (u t) x
  let Z := fun t => ∫ x, (T - t)⁻¹ * u t x ^ 2 * z t x ∂ν t
  let U := fun t => ∫ x, u t x ^ 2 *
    |perelmanDifferentialBracket (g t) (T - t) (kernelPotential g K t T p) x - W| ∂ν t
  let V := fun t => ∫ x, u t x ^ 2 * |kernelSolitonTrace g K t T p x| ∂ν t
  let P := fun t => ∫ x, |u t x * v t x| * |z t x| ∂ν t
  let R := fun t => ∫ x, |q t x - Q t| * |z t x| ∂ν t
  let c := (T - d)⁻¹
  let G := fun t => c ^ 2 * (U t + 2 * V t) + 2 * c * (P t + R t + η * Q t)
  have hc : 0 ≤ c := inv_nonneg.mpr (sub_nonneg.mpr hdT.le)
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have haT := has.trans_lt (hsd.trans_lt hdT)
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hqc : ContinuousOn (Function.uncurry q) (Icc s d ×ˢ univ) :=
    (contMDiffOn_gradient_energy_of_joint_metric_within_normed g hmetric hu).continuousOn
  have hzc : ContinuousOn (Function.uncurry z) (Icc s d ×ˢ univ) :=
    ((kernelPotential_contMDiffOn_earlier hK hTb p).continuousOn.mono
      (fun w hw => ⟨⟨has.trans hw.1.1, hw.1.2.trans_lt hdT⟩, hw.2⟩)).sub continuousOn_const
  have hQc : ContinuousOn Q (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime q hqc
  have hUc : ContinuousOn U (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime _ (by
      intro w hw
      exact ((hu.continuousOn w hw).pow 2).mul
        ((((kernelPotential_bracket_contMDiffOn_closed_band hK hg has hdT hTb p).continuousOn
          w hw).sub continuousWithinAt_const).abs))
  have hVc : ContinuousOn V (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime _ (by
      intro w hw
      exact ((hu.continuousOn w hw).pow 2).mul
        (((kernelSolitonTrace_contMDiffOn_closed_band hK hg has hdT hTb p).continuousOn
          w hw).abs))
  have hZc : ContinuousOn Z (Icc s d) :=
    integral_scaled_sq_kernelPotential_continuousOn_closed_band hK hg has hdT hTb
      p W u hu.continuousOn
  have hPi : IntegrableOn P (Icc s d) := by
    have hi := (heat_residual_product_time_integrable_and_le hK hg has hsd hdT hTb
      p u (fun t x => u t x * z t x) hu (by
        intro w hw
        exact (hu.continuousOn w hw).mul (hzc w hw))).1
    have heq : P = (fun t => ∫ x, |v t x| * |u t x * z t x| ∂ν t) := by
      funext t
      apply integral_congr_ae
      filter_upwards with x
      simp only [abs_mul]
      ring
    rw [heq]
    exact hi
  have hRi : IntegrableOn R (Icc s d) :=
    (weighted_fluctuation_time_integrable_and_le hK hg has hsd hdT hTb p q z hqc hzc).1
  have hUi : IntervalIntegrable U volume s d :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hsd] using hUc)
  have hVi : IntervalIntegrable V volume s d :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hsd] using hVc)
  have hQi : IntervalIntegrable Q volume s d :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hsd] using hQc)
  have hPi' : IntervalIntegrable P volume s d :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hsd).mpr hPi
  have hRi' : IntervalIntegrable R volume s d :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hsd).mpr hRi
  have hUV := hUi.add (hVi.const_mul 2)
  have hPR := (hPi'.add hRi').add (hQi.const_mul η)
  have hGi : IntervalIntegrable G volume s d := (hUV.const_mul _).add (hPR.const_mul _)
  have hQ0 (t : ℝ) : 0 ≤ Q t := integral_nonneg (fun x => normGradSqFun_nonneg (g t) (u t) x)
  have hU0 (t : ℝ) : 0 ≤ U t :=
    integral_nonneg (fun x => mul_nonneg (sq_nonneg _) (abs_nonneg _))
  have hV0 (t : ℝ) : 0 ≤ V t :=
    integral_nonneg (fun x => mul_nonneg (sq_nonneg _) (abs_nonneg _))
  have hP0 (t : ℝ) : 0 ≤ P t :=
    integral_nonneg (fun x => mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hR0 (t : ℝ) : 0 ≤ R t :=
    integral_nonneg (fun x => mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hG0 (t : ℝ) : 0 ≤ G t := add_nonneg
    (mul_nonneg (sq_nonneg c) (add_nonneg (hU0 t) (mul_nonneg (by norm_num) (hV0 t))))
    (mul_nonneg (mul_nonneg (by norm_num) hc)
      (add_nonneg (add_nonneg (hP0 t) (hR0 t)) (mul_nonneg hη (hQ0 t))))
  have hZdiff : DifferentiableOn ℝ Z (Ioo s d) := by
    intro t ht
    have hd := integral_scaled_sq_kernelPotential_hasDerivAt_on S hS hflow hg hK
      isOpen_Ioo (fun r hr => ⟨has.trans_lt hr.1, hr.2.trans hdT⟩) ht hTb p W
      (hu.mono (prod_mono Ioo_subset_Icc_self Subset.rfl))
    exact hd.differentiableAt.differentiableWithinAt
  have hderiv (t : ℝ) (ht : t ∈ Ioo s d) : |deriv Z t| ≤ G t := by
    have hb := abs_deriv_integral_scaled_sq_kernelPotential_le S hS hflow hg hK
      has hdT hTb ht p W u hu
    have hτ : 0 ≤ (T - t)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr (ht.2.trans hdT).le)
    have hi : (T - t)⁻¹ ≤ c :=
      inv_anti₀ (sub_pos.mpr hdT) (sub_le_sub_left ht.2.le T)
    have hi2 : ((T - t) ^ 2)⁻¹ ≤ c ^ 2 := by
      rw [← inv_pow]
      simpa only [pow_two] using mul_self_le_mul_self hτ hi
    have hm : Q t * |∫ x, z t x ∂ν t| ≤ η * Q t := by
      simpa only [mul_comm η] using mul_le_mul_of_nonneg_left (hmean t ht) (hQ0 t)
    apply hb.trans
    exact add_le_add
      (mul_le_mul_of_nonneg_right hi2
        (add_nonneg (hU0 t) (mul_nonneg (by norm_num) (hV0 t))))
      (mul_le_mul (mul_le_mul_of_nonneg_left hi (by norm_num))
        (add_le_add le_rfl hm)
        (add_nonneg (add_nonneg (hP0 t) (hR0 t))
          (mul_nonneg (hQ0 t) (abs_nonneg _)))
        (mul_nonneg (by norm_num) hc))
  have htotal : (∫ t in s..d, G t) ≤ c ^ 2 * (A + 2 * B) + 2 * c * (C + D + η * F) := by
    change (∫ t in s..d, c ^ 2 * (U t + 2 * V t) +
      2 * c * (P t + R t + η * Q t)) ≤ _
    rw [intervalIntegral.integral_add (hUV.const_mul _) (hPR.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hUi (hVi.const_mul 2),
      intervalIntegral.integral_add (hPi'.add hRi') (hQi.const_mul η),
      intervalIntegral.integral_add hPi' hRi',
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left
        (add_le_add hA (mul_le_mul_of_nonneg_left hB (by norm_num))) (sq_nonneg c))
      (mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add hC hD) (mul_le_mul_of_nonneg_left hF hη))
        (mul_nonneg (by norm_num) hc))
  intro t ht
  have hsub : Icc s t ⊆ Icc s d := Icc_subset_Icc le_rfl ht.2
  have hb := norm_sub_le_integral_of_norm_deriv_le_of_le ht.1 (hZc.mono hsub)
    (hZdiff.mono (Ioo_subset_Ioo le_rfl ht.2))
    (Filter.Eventually.of_forall (fun r hr => by
      simpa only [Real.norm_eq_abs] using hderiv r ⟨hr.1, hr.2.trans_le ht.2⟩))
    (hGi.mono_set (by simpa only [uIcc_of_le ht.1, uIcc_of_le hsd] using hsub))
  have hmono := intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (Filter.Eventually.of_forall hG0) hGi
  apply le_trans _ (hmono.trans htotal)
  simpa only [Real.norm_eq_abs] using hb

end RicciFlow.Bamler.Entropy
