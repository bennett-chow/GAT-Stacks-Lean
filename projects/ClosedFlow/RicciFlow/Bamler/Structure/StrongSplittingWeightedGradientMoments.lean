/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StrongSplittingGradientMoments
import RicciFlow.Bamler.Structure.WeightedInnerSlab
import RicciFlow.Geometry.Operator.Gradient.ZeroDimension

/-! # Exponential moments of strong-coordinate gradient energy

The doubled gradient moment and the actual exponential potential mass
control both endpoint and time-integrated observables for the weighted Hessian
energies in Bamler III `Prop_properties_splitting_map`, `eq_int_nab2nab_p`.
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

/-- Uniform exponential gradient-energy moments from the doubled unweighted
moment and the actual potential mass. No entropy lower bound is needed. -/
theorem IsStrongSplittingMap.gradient_energy_exp_moment_le_on_epsilon_band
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
    (hm : 1 ≤ m) (hmp : (4 * m : ℝ) ≤ ε⁻¹) (hα : α ∈ Icc (0 : ℝ) (1 / 4)) (i : Fin k) :
    (∫ x, normGradSqFun (S.base.metric t) (y i t) x ^ m *
      Real.exp (α * kernelPotential S.base.metric K t T z x)
      ∂conjugateKernelMeasure S.base.metric K T z t) ≤
      (1 + δ) ^ m * Real.sqrt (Real.exp (11 * (Module.finrank ℝ E : ℝ))) := by
  have hε0 := hε.1
  have hεsq : ε ^ 2 ≤ ε := by nlinarith only [mul_nonneg hε.1.le (sub_nonneg.mpr hε.2.le)]
  have hδhalf : δ ≤ ε / 2 := by linarith only [hsmall, hεsq]
  have hδε : δ ≤ ε := by linarith only [hδhalf, hε.1]
  have hδ1 : δ < 1 := hδε.trans_lt hε.2
  have hord := splitting_time_order (T := T) hδ hδ1 hr
  have htδ : t ∈ Icc (splittingStart T δ r) (splittingEnd T δ r) := by
    refine ⟨?_, ?_⟩
    · exact (sub_le_sub_left
        (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hδε) (sq_nonneg r)) T).trans ht.1
    · exact ht.2.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right hδε (sq_nonneg r)) T)
  have htT := ht.2.trans_lt (splitting_time_order hε.1 hε.2 hr).2
  let ν := conjugateKernelMeasure S.base.metric K T z t
  let := hK.isProbabilityMeasure_conjugate (ha.trans htδ.1) htT.le hTb z
  have hδ0 : 0 ≤ 1 + δ := by linarith only [hδ]
  by_cases hn : Module.finrank ℝ E = 0
  · simp only [normGradSqFun_eq_zero_of_finrank_eq_zero hn,
      zero_pow (show m ≠ 0 by omega), zero_mul, integral_zero]
    exact mul_nonneg (pow_nonneg hδ0 _) (Real.sqrt_nonneg _)
  let : NeZero (Module.finrank ℝ E) := ⟨hn⟩
  have hcarrierδ : Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.carrier :=
    fun q hq => hcarrier ⟨ha.trans hq.1, hq.2.trans hord.2.le⟩
  have hflowδ : Ioo (splittingStart T δ r) T ⊆ J.regular :=
    fun q hq => hflow ⟨ha.trans_lt hq.1, hq.2⟩
  have hmoment := hy.gradient_energy_moment_le_on_epsilon_band hS hK hg ha hTb
    hflowδ hcarrierδ hδ hε hsmall hr ht (m := 2 * m) (by omega)
    (by push_cast; nlinarith only [hmp]) i
  let R := Real.sqrt (r ^ 2 / ε)
  have hRpos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR2 : R ^ 2 = r ^ 2 / ε := Real.sq_sqrt (by positivity)
  have hinv : 2 / ε ≤ δ⁻¹ := by
    have hh := inv_anti₀ hδ hδhalf
    convert hh using 1
    ring
  have houter : a ≤ T - 2 * R ^ 2 := by
    have hh := mul_le_mul_of_nonneg_right hinv (sq_nonneg r)
    rw [hR2]
    dsimp only [splittingStart] at ha
    have he : (2 / ε) * r ^ 2 = 2 * (r ^ 2 / ε) := by ring
    rw [he] at hh
    linarith only [ha, hh]
  have hinner : t ∈ Ico (T - (19 / 10) * R ^ 2) T := by
    refine ⟨?_, htT⟩
    rw [hR2]
    dsimp only [splittingStart] at ht
    have he : ε⁻¹ * r ^ 2 = r ^ 2 / ε := by ring
    rw [he] at ht
    nlinarith only [ht.1, div_nonneg (sq_nonneg r) hε.1.le]
  have hmass := integral_exp_kernelPotential_le_on_inner_slab S hS hflow hcarrier hg hK
    houter hRpos hTb hinner z (α := 2 * α)
    ⟨by linarith only [hα.1], by linarith only [hα.2]⟩
  have hmass' : (∫ x, Real.exp (2 * α *
      kernelPotential S.base.metric K t T z x) ∂ν) ≤
      Real.exp (11 * (Module.finrank ℝ E : ℝ)) := by
    apply hmass.trans (Real.exp_le_exp.mpr ?_)
    have hh := mul_le_mul_of_nonneg_left (show 2 * α ≤ 1 by linarith only [hα.2])
      (show 0 ≤ 11 * (Module.finrank ℝ E : ℝ) by positivity)
    simpa only [mul_one] using hh
  let Q := normGradSqFun (S.base.metric t) (y i t)
  let f := kernelPotential S.base.metric K t T z
  have hu : ContMDiff I 𝓘(ℝ) ∞ (y i t) := contMDiffOn_univ.mp
    ((hy.smooth i).comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun x _ => ⟨htδ, mem_univ x⟩))
  have hQc : Continuous Q := (normGradSqFun_contMDiff (S.base.metric t) hu).continuous
  have hw : Continuous (fun x => Real.exp (α * f x)) :=
    Real.continuous_exp.comp
      ((kernelPotential_contMDiff hK
        (ha.trans htδ.1) htT hTb z).continuous.const_mul α)
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall (fun x => pow_nonneg (normGradSqFun_nonneg _ _ x) m))
    (Filter.Eventually.of_forall (fun x => (Real.exp_pos (α * f x)).le))
    ((hQc.pow m).memLp_of_hasCompactSupport (μ := ν) (HasCompactSupport.of_compactSpace _))
    (hw.memLp_of_hasCompactSupport (μ := ν) (HasCompactSupport.of_compactSpace _))
  have heW (x : M) : (Real.exp (α * f x)) ^ (2 : ℝ) = Real.exp (2 * α * f x) := by
    rw [Real.rpow_two, pow_two, ← Real.exp_add]
    congr 1
    ring
  simp only [heW, Real.rpow_two, ← pow_mul, Nat.mul_comm m 2, ← Real.sqrt_eq_rpow] at hcs
  apply hcs.trans
  have hroot : Real.sqrt ((1 + δ) ^ (2 * m)) = (1 + δ) ^ m := by
    rw [Nat.mul_comm 2 m, pow_mul, Real.sqrt_sq (pow_nonneg hδ0 m)]
  simpa only [hroot] using mul_le_mul (Real.sqrt_le_sqrt hmoment)
    (Real.sqrt_le_sqrt hmass') (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- The same exponential gradient moment is time-integrable on the original
epsilon band, with a homogeneous bound for the full time integral. -/
theorem IsStrongSplittingMap.gradient_energy_exp_moment_time_integrable_and_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r α : ℝ} {z : M} {k m : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r z y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular)
    (hcarrier : Icc a T ⊆ J.carrier)
    (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hsmall : δ ≤ ε ^ 2 / 2) (hr : 0 < r)
    (hm : 1 ≤ m) (hmp : (4 * m : ℝ) ≤ ε⁻¹) (hα : α ∈ Icc (0 : ℝ) (1 / 4)) (i : Fin k) :
    let ν := fun t => conjugateKernelMeasure S.base.metric K T z t
    let F := fun t => ∫ x, normGradSqFun (S.base.metric t) (y i t) x ^ m *
      Real.exp (α * kernelPotential S.base.metric K t T z x) ∂ν t
    IntervalIntegrable F volume (splittingStart T ε r) (splittingEnd T ε r) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤
        r ^ 2 / ε * ((1 + δ) ^ m * Real.sqrt (Real.exp (11 * (Module.finrank ℝ E : ℝ)))) := by
  let s := splittingStart T ε r
  let d := splittingEnd T ε r
  let g := S.base.metric
  let ν := fun t => conjugateKernelMeasure g K T z t
  let W := fun t x => normGradSqFun (g t) (y i t) x ^ m *
    Real.exp (α * kernelPotential g K t T z x)
  let F := fun t => ∫ x, W t x ∂ν t
  let C := (1 + δ) ^ m * Real.sqrt (Real.exp (11 * (Module.finrank ℝ E : ℝ)))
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
  have hf := (kernelPotential_contMDiffOn_earlier hK hTb z).mono
    (prod_mono (show Icc s d ⊆ Ico a T from fun t ht =>
      ⟨(htime ht).1, ht.2.trans_lt horder.2⟩) Subset.rfl)
  have he : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M => Real.exp (α * kernelPotential g K q.1 T z q.2))
      (Icc s d ×ˢ univ) :=
    Real.contDiff_exp.contMDiff.comp_contMDiffOn (contMDiffOn_const.mul hf)
  have hW : ContinuousOn (Function.uncurry W) (Icc s d ×ˢ univ) :=
    ((hQ.pow m).mul he).continuousOn
  have hFc : ContinuousOn F (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg
      ((ha.trans hstart).trans_lt (horder.1.trans horder.2)) hTb z htime W hW
  have hFi := hFc.intervalIntegrable_of_Icc (μ := volume) horder.1.le
  refine ⟨hFi, ?_⟩
  calc
    _ ≤ ∫ _t in s..d, C := intervalIntegral.integral_mono_on horder.1.le hFi
      intervalIntegrable_const (fun t ht => hy.gradient_energy_exp_moment_le_on_epsilon_band
        hS hK hg ha hTb hflow hcarrier hδ hε hsmall hr ht hm hmp hα i)
    _ = (d - s) * C := by rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ r ^ 2 / ε * C := by
      apply mul_le_mul_of_nonneg_right ?_ (mul_nonneg
        (pow_nonneg (by linarith only [hδ]) _) (Real.sqrt_nonneg _))
      dsimp only [s, d, splittingStart, splittingEnd]
      have heq : ε⁻¹ * r ^ 2 = r ^ 2 / ε := by ring
      rw [heq]
      nlinarith only [mul_nonneg hε.1.le (sq_nonneg r)]

end RicciFlow.Bamler.Structure
