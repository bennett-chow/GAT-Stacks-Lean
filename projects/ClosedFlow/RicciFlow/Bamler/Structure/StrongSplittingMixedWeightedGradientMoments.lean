/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StrongSplittingWeightedGradientMoments
import RicciFlow.MeasureTheory.Integral.SqrtProducts

/-! # Mixed exponential gradient moments

Weighted Cauchy--Schwarz controls the actual mixed observable needed for
Bamler III `eq_int_nab2nab_p`, including equal coordinate indices.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Calculus RicciFlow.Geometry.Operator
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual mixed gradient observable is uniformly bounded at each target
time, with no entropy or distinct-coordinate hypothesis. -/
theorem IsStrongSplittingMap.mixed_gradient_energy_exp_moment_le_on_epsilon_band
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r t α : ℝ} {z : M} {k m : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r z y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular)
    (hcarrier : Icc a T ⊆ J.carrier)
    (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hsmall : δ ≤ ε ^ 2 / 2) (hr : 0 < r)
    (ht : t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r))
    (hm : 1 ≤ m) (hmp : (8 * m : ℝ) ≤ ε⁻¹) (hα : α ∈ Icc (0 : ℝ) (1 / 4)) (i j : Fin k) :
    (∫ x, normGradSqFun (S.base.metric t) (y i t) x *
      normGradSqFun (S.base.metric t) (y j t) x ^ m *
      Real.exp (α * kernelPotential S.base.metric K t T z x)
      ∂conjugateKernelMeasure S.base.metric K T z t) ≤
      (1 + δ) ^ (m + 1) * Real.sqrt (Real.exp (11 * (Module.finrank ℝ E : ℝ))) := by
  let ν := conjugateKernelMeasure S.base.metric K T z t
  let Q := normGradSqFun (S.base.metric t) (y i t)
  let P := normGradSqFun (S.base.metric t) (y j t)
  let w := fun x => Real.exp (α * kernelPotential S.base.metric K t T z x)
  let D := Real.sqrt (Real.exp (11 * (Module.finrank ℝ E : ℝ)))
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hQbound := hy.gradient_energy_exp_moment_le_on_epsilon_band hS hK hg ha hTb
    hflow hcarrier hδ hε hsmall hr ht (m := 2) (by omega)
    (by norm_num; linarith only [hmR, hmp]) hα i
  have hPbound := hy.gradient_energy_exp_moment_le_on_epsilon_band hS hK hg ha hTb
    hflow hcarrier hδ hε hsmall hr ht (m := 2 * m) (by omega)
    (by push_cast; nlinarith only [hmp]) hα j
  have hεsq : ε ^ 2 ≤ ε := by nlinarith only [mul_nonneg hε.1.le (sub_nonneg.mpr hε.2.le)]
  have hδε : δ ≤ ε := by linarith only [hsmall, hεsq, hε.1]
  have htδ : t ∈ Icc (splittingStart T δ r) (splittingEnd T δ r) := by
    refine ⟨?_, ?_⟩
    · exact (sub_le_sub_left
        (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hδε) (sq_nonneg r)) T).trans ht.1
    · exact ht.2.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right hδε (sq_nonneg r)) T)
  have htT := ht.2.trans_lt (splitting_time_order hε.1 hε.2 hr).2
  let := hK.isProbabilityMeasure_conjugate (ha.trans htδ.1) htT.le hTb z
  have hyc (l : Fin k) : ContMDiff I 𝓘(ℝ) ∞ (y l t) := contMDiffOn_univ.mp
    ((hy.smooth l).comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun x _ => ⟨htδ, mem_univ x⟩))
  have hQc : Continuous Q := (normGradSqFun_contMDiff (S.base.metric t) (hyc i)).continuous
  have hPc : Continuous P := (normGradSqFun_contMDiff (S.base.metric t) (hyc j)).continuous
  have hwc : Continuous w := Real.continuous_exp.comp
    ((kernelPotential_contMDiff hK (ha.trans htδ.1) htT hTb z).continuous.const_mul α)
  have hQ0 (x : M) : 0 ≤ Q x := normGradSqFun_nonneg _ _ _
  have hP0 (x : M) : 0 ≤ P x := normGradSqFun_nonneg _ _ _
  have hw0 (x : M) : 0 ≤ w x := (Real.exp_pos _).le
  have hFi : Integrable (fun x => Q x ^ 2 * w x) ν :=
    ((hQc.pow 2).mul hwc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hGi : Integrable (fun x => P x ^ (2 * m) * w x) ν :=
    ((hPc.pow _).mul hwc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcs := integral_sqrt_mul_sqrt_le hFi hGi
    (fun x => mul_nonneg (sq_nonneg _) (hw0 x))
    (fun x => mul_nonneg (pow_nonneg (hP0 x) _) (hw0 x))
  have hpow (a : ℝ) : a ^ (2 * m) = (a ^ m) ^ 2 := by
    rw [Nat.mul_comm 2 m, pow_mul]
  have hδ0 : 0 ≤ 1 + δ := by linarith only [hδ]
  change (∫ x, Q x * P x ^ m * w x ∂ν) ≤ (1 + δ) ^ (m + 1) * D
  calc
    _ = ∫ x, Real.sqrt (Q x ^ 2 * w x) * Real.sqrt (P x ^ (2 * m) * w x) ∂ν := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [hpow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hQ0 x),
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg (hP0 x) m)]
      calc
        _ = Q x * P x ^ m * (Real.sqrt (w x)) ^ 2 := by rw [Real.sq_sqrt (hw0 x)]
        _ = _ := by ring
    _ ≤ Real.sqrt (∫ x, Q x ^ 2 * w x ∂ν) *
        Real.sqrt (∫ x, P x ^ (2 * m) * w x ∂ν) := hcs
    _ ≤ Real.sqrt ((1 + δ) ^ 2 * D) * Real.sqrt ((1 + δ) ^ (2 * m) * D) :=
      mul_le_mul (Real.sqrt_le_sqrt hQbound) (Real.sqrt_le_sqrt hPbound)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [hpow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hδ0,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg hδ0 m), pow_succ]
      calc
        _ = (1 + δ) ^ m * (1 + δ) * Real.sqrt D ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]

/-- The mixed exponential gradient moment is time-integrable on the original
epsilon band, with a homogeneous bound for the full time integral. -/
theorem IsStrongSplittingMap.mixed_gradient_energy_exp_moment_time_integrable_and_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r α : ℝ} {z : M} {k m : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r z y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular)
    (hcarrier : Icc a T ⊆ J.carrier)
    (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hsmall : δ ≤ ε ^ 2 / 2) (hr : 0 < r)
    (hm : 1 ≤ m) (hmp : (8 * m : ℝ) ≤ ε⁻¹) (hα : α ∈ Icc (0 : ℝ) (1 / 4)) (i j : Fin k) :
    let ν := fun t => conjugateKernelMeasure S.base.metric K T z t
    let F := fun t => ∫ x, normGradSqFun (S.base.metric t) (y i t) x *
      normGradSqFun (S.base.metric t) (y j t) x ^ m *
      Real.exp (α * kernelPotential S.base.metric K t T z x) ∂ν t
    IntervalIntegrable F volume (splittingStart T ε r) (splittingEnd T ε r) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤
        r ^ 2 / ε * ((1 + δ) ^ (m + 1) * Real.sqrt (Real.exp (11 * (Module.finrank ℝ E : ℝ)))) := by
  let s := splittingStart T ε r
  let d := splittingEnd T ε r
  let g := S.base.metric
  let ν := fun t => conjugateKernelMeasure g K T z t
  let W := fun t x => normGradSqFun (g t) (y i t) x *
    normGradSqFun (g t) (y j t) x ^ m *
    Real.exp (α * kernelPotential g K t T z x)
  let F := fun t => ∫ x, W t x ∂ν t
  let C := (1 + δ) ^ (m + 1) * Real.sqrt (Real.exp (11 * (Module.finrank ℝ E : ℝ)))
  change IntervalIntegrable F volume s d ∧ (∫ t in s..d, F t) ≤ r ^ 2 / ε * C
  have hεsq : ε ^ 2 ≤ ε := by nlinarith only [mul_nonneg hε.1.le (sub_nonneg.mpr hε.2.le)]
  have hδε : δ ≤ ε := by linarith only [hsmall, hεsq, hε.1]
  have hstart : splittingStart T δ r ≤ s :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hδε) (sq_nonneg r)) T
  have hend : d ≤ splittingEnd T δ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hδε (sq_nonneg r)) T
  have hsub := Icc_subset_Icc hstart hend
  have horder := splitting_time_order (T := T) hε.1 hε.2 hr
  have htime : Icc s d ⊆ Icc a T := fun t ht =>
    ⟨ha.trans (hsub ht).1, ht.2.trans horder.2.le⟩
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hQ := contMDiffOn_gradient_energy_of_joint_metric_within_normed g hmetric
    ((hy.smooth i).mono (prod_mono hsub Subset.rfl))
  have hP := contMDiffOn_gradient_energy_of_joint_metric_within_normed g hmetric
    ((hy.smooth j).mono (prod_mono hsub Subset.rfl))
  have hf := (kernelPotential_contMDiffOn_earlier hK hTb z).mono
    (prod_mono (show Icc s d ⊆ Ico a T from fun t ht =>
      ⟨(htime ht).1, ht.2.trans_lt horder.2⟩) Subset.rfl)
  have he : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M => Real.exp (α * kernelPotential g K q.1 T z q.2))
      (Icc s d ×ˢ univ) :=
    Real.contDiff_exp.contMDiff.comp_contMDiffOn (contMDiffOn_const.mul hf)
  have hW : ContinuousOn (Function.uncurry W) (Icc s d ×ˢ univ) :=
    ((hQ.mul (hP.pow m)).mul he).continuousOn
  have hFc : ContinuousOn F (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg
      ((ha.trans hstart).trans_lt (horder.1.trans horder.2)) hTb z htime W hW
  have hFi := hFc.intervalIntegrable_of_Icc (μ := volume) horder.1.le
  refine ⟨hFi, ?_⟩
  calc
    _ ≤ ∫ _t in s..d, C := intervalIntegral.integral_mono_on horder.1.le hFi
      intervalIntegrable_const (fun t ht => hy.mixed_gradient_energy_exp_moment_le_on_epsilon_band
        hS hK hg ha hTb hflow hcarrier hδ hε hsmall hr ht hm hmp hα i j)
    _ = (d - s) * C := by rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ r ^ 2 / ε * C := by
      apply mul_le_mul_of_nonneg_right ?_ (mul_nonneg
        (pow_nonneg (by linarith only [hδ]) _) (Real.sqrt_nonneg _))
      dsimp only [s, d, splittingStart, splittingEnd]
      have heq : ε⁻¹ * r ^ 2 = r ^ 2 / ε := by ring
      rw [heq]
      nlinarith only [mul_nonneg hε.1.le (sq_nonneg r)]

end RicciFlow.Bamler.Structure
