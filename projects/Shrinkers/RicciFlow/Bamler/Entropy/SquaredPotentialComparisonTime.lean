/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.SquaredPotentialComparisonBound
import RicciFlow.Bamler.Entropy.SquaredPotentialMomentRegularity
import RicciFlow.Bamler.Entropy.PointedScalarSolitonRegularity

/-! # Integrated comparison of the potential moment and twice the gradient mean -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Integrated bracket, trace and test-Laplacian budgets bound the
approximate twice-mean error. All integrability follows from the original
closed-band smoothness, and the potential anchor remains arbitrary. -/
theorem sq_kernelPotential_comparison_time_integrable_and_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T A B C : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (W : ℝ) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (hA : (∫ t in s..d, ∫ x, u t x ^ 2 *
      |perelmanDifferentialBracket (g t) (T - t) (kernelPotential g K t T p) x - W|
      ∂conjugateKernelMeasure g K T p t) ≤ A)
    (hB : (∫ t in s..d, ∫ x, u t x ^ 2 * |kernelSolitonTrace g K t T p x|
      ∂conjugateKernelMeasure g K T p t) ≤ B)
    (hC : (∫ t in s..d, ∫ x,
      |u t x * laplacian (LeviCivita (g t)) (g t) (u t) x|
      ∂conjugateKernelMeasure g K T p t) ≤ C) :
    let ν := fun t => conjugateKernelMeasure g K T p t
    let Z := fun t => ∫ x, (T - t)⁻¹ * u t x ^ 2 *
      (kernelPotential g K t T p x - ((Module.finrank ℝ E : ℝ) / 2 + W)) ∂ν t
    let Q := fun t => ∫ x, normGradSqFun (g t) (u t) x ∂ν t
    IntegrableOn (fun t => |Z t - 2 * Q t|) (Icc s d) ∧
      (∫ t in s..d, |Z t - 2 * Q t|) ≤ (T - d)⁻¹ * (A + B) + 2 * C := by
  let ν := fun t => conjugateKernelMeasure g K T p t
  let f := fun t => kernelPotential g K t T p
  let z := fun t x => f t x - ((Module.finrank ℝ E : ℝ) / 2 + W)
  let q := fun t => normGradSqFun (g t) (u t)
  let l := fun t => laplacian (LeviCivita (g t)) (g t) (u t)
  let w := fun t x => perelmanDifferentialBracket (g t) (T - t) (f t) x - W
  let Z := fun t => ∫ x, (T - t)⁻¹ * u t x ^ 2 * z t x ∂ν t
  let Q := fun t => ∫ x, q t x ∂ν t
  let F := fun t => |Z t - 2 * Q t|
  let U := fun t => ∫ x, u t x ^ 2 * |w t x| ∂ν t
  let V := fun t => ∫ x, u t x ^ 2 * |kernelSolitonTrace g K t T p x| ∂ν t
  let P := fun t => ∫ x, |u t x * l t x| ∂ν t
  let G := fun t => (T - d)⁻¹ * (U t + V t) + 2 * P t
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have haT := has.trans_lt (hsd.trans_lt hdT)
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hqc : ContinuousOn (Function.uncurry q) (Icc s d ×ˢ univ) :=
    (contMDiffOn_gradient_energy_of_joint_metric_within_normed g hmetric hu).continuousOn
  have hlc : ContinuousOn (Function.uncurry l) (Icc s d ×ˢ univ) :=
    (contMDiffOn_laplacian_of_joint_metric_within_normed g hmetric hu).continuousOn
  have hwc : ContinuousOn (Function.uncurry w) (Icc s d ×ˢ univ) := by
    intro z hz
    exact ((kernelPotential_bracket_contMDiffOn_closed_band hK hg has hdT hTb p).continuousOn
      z hz).sub continuousWithinAt_const
  have hBc := (kernelSolitonTrace_contMDiffOn_closed_band hK hg has hdT hTb p).continuousOn
  have hZc : ContinuousOn Z (Icc s d) :=
    integral_scaled_sq_kernelPotential_continuousOn_closed_band hK hg has hdT hTb
      p W u hu.continuousOn
  have hQc : ContinuousOn Q (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime q hqc
  have hFc : ContinuousOn F (Icc s d) := (hZc.sub (hQc.const_mul 2)).abs
  have hUc : ContinuousOn U (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime _
      (by intro z hz; exact ((hu.continuousOn z hz).pow 2).mul ((hwc z hz).abs))
  have hVc : ContinuousOn V (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime _
      (by intro z hz; exact ((hu.continuousOn z hz).pow 2).mul ((hBc z hz).abs))
  have hPc : ContinuousOn P (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime _
      (by intro z hz; exact ((hu.continuousOn z hz).mul (hlc z hz)).abs)
  have hp (t : ℝ) (ht : t ∈ Icc s d) : F t ≤ G t := by
    have hut : ContMDiff I 𝓘(ℝ) ∞ (u t) :=
      hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun x => ⟨ht, mem_univ x⟩)
    have hh := abs_integral_sq_kernelPotential_sub_twice_gradient_le hK
      (htime ht).1 (ht.2.trans_lt hdT) hTb p W hut
    apply hh.trans
    exact add_le_add (mul_le_mul_of_nonneg_right
      (inv_anti₀ (sub_pos.mpr hdT) (sub_le_sub_left ht.2 T))
      (add_nonneg (integral_nonneg (fun x => mul_nonneg (sq_nonneg _) (abs_nonneg _)))
        (integral_nonneg (fun x => mul_nonneg (sq_nonneg _) (abs_nonneg _))))) le_rfl
  have hFi : IntervalIntegrable F volume s d :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hsd] using hFc)
  have hUi : IntervalIntegrable U volume s d :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hsd] using hUc)
  have hVi : IntervalIntegrable V volume s d :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hsd] using hVc)
  have hPi : IntervalIntegrable P volume s d :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hsd] using hPc)
  have hGi : IntervalIntegrable G volume s d := ((hUi.add hVi).const_mul _).add (hPi.const_mul 2)
  have hb := intervalIntegral.integral_mono_on hsd hFi hGi hp
  have hG : (∫ t in s..d, G t) ≤ (T - d)⁻¹ * (A + B) + 2 * C := by
    change (∫ t in s..d, (T - d)⁻¹ * (U t + V t) + 2 * P t) ≤ _
    rw [intervalIntegral.integral_add ((hUi.add hVi).const_mul _) (hPi.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hUi hVi]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add hA hB) (inv_nonneg.mpr (sub_nonneg.mpr hdT.le)))
      (mul_le_mul_of_nonneg_left hC (by norm_num))
  exact ⟨hFc.integrableOn_Icc, hb.trans hG⟩

end RicciFlow.Bamler.Entropy
