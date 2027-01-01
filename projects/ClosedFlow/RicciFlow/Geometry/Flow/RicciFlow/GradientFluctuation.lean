/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.GradientFluctuation
import RicciFlow.Analysis.Heat.Evolving.GradientMoment
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity
import RicciFlow.Geometry.Operator.Gradient.FamilyContinuity
import RicciFlow.Geometry.Operator.Hessian.IntrinsicFamilyContinuity
import RicciFlow.Geometry.Flow.RicciFlow.HeatKernel
import RicciFlow.MeasureTheory.Integral.SqrtProducts
import RicciFlow.Geometry.Metric.Family.TensorNormContinuity

/-! # Time-integrated gradient-square fluctuation

Joint smoothness on the actual closed time band gives all integrability.
The estimate uses only the Hessian and gradient energies on that band.
-/

set_option autoImplicit false
noncomputable section
open Bundle Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [CompactSpace M] in
private theorem hessian_sq_continuousOn
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s d : ℝ} (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hsd : s < d) (htime : Icc s d ⊆ Icc a b) (hcarrier : Icc s d ⊆ J.carrier)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ)) :
    ContinuousOn (fun z : ℝ × M => normSq0S (S.base.metric z.1) z.2 2
      (hessTensorAt (S.base.metric z.1) (u z.1) z.2)) (Icc s d ×ˢ univ) := by
  have hmetric := hg.contMDiffOn.mono (prod_mono htime Subset.rfl)
  have hH := hessTensorAt_family_continuousOn S.base.metric (uniqueDiffOn_Icc hsd) hmetric u hu
  have hgm : tensor0SFamilyContinuousOnSet 2 (Icc s d)
      (fun t x => metricTensorField (S.base.metric t) x) := by
    simpa only [SolutionOn.family_metric] using hS.smoothMetric.metricTensor_cont.mono hcarrier
  exact continuousOn_normSq0S_family S.base.metric
    (fun t x => hessTensorAt (S.base.metric t) (u t) x) hgm hH

/-- The spatial fluctuation of the gradient square is time-integrable and
controlled by the two actual integrated energies. No selfsimilarity or
entropy premise is needed. The zero-length interval is included. -/
theorem gradient_sq_fluctuation_time_integrable_and_le
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s d T : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (hcarrier : Icc s d ⊆ J.carrier) (p : M) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ)) :
    let ν := fun t => conjugateKernelMeasure S.base.metric K T p t
    let q := fun t => normGradSqFun (S.base.metric t) (u t)
    let F := fun t => ∫ x, |q t x - ∫ y, q t y ∂ν t| ∂ν t
    IntegrableOn F (Icc s d) ∧
      (∫ t in s..d, F t) ≤ 4 * Real.sqrt (2 * (T - s)) *
        Real.sqrt (∫ t in s..d, ∫ x, normSq0S (S.base.metric t) x 2
          (hessTensorAt (S.base.metric t) (u t) x) ∂ν t) *
        Real.sqrt (∫ t in s..d, ∫ x, q t x ∂ν t) := by
  rcases eq_or_lt_of_le hsd with rfl | hsd'
  · simp only [Icc_self, intervalIntegral.integral_same, Real.sqrt_zero, mul_zero, le_refl,
      and_true]
    exact integrableOn_singleton
      (hx := by rw [Real.volume_singleton]; exact ENNReal.zero_lt_top)
  let ν := fun t => conjugateKernelMeasure S.base.metric K T p t
  let q := fun t => normGradSqFun (S.base.metric t) (u t)
  let h := fun t x => normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (u t) x)
  let Q := fun t => ∫ x, q t x ∂ν t
  let H₂ := fun t => ∫ x, h t x ∂ν t
  let F := fun t => ∫ x, |q t x - Q t| ∂ν t
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hqc : ContinuousOn (Function.uncurry q) (Icc s d ×ˢ univ) :=
    gradient_norm_sq_continuousOn_family S.base.metric hmetric u hu
  have hQc : ContinuousOn Q (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg (has.trans_lt (hsd'.trans hdT)) hTb p
      htime q hqc
  have hhc : ContinuousOn (Function.uncurry h) (Icc s d ×ˢ univ) :=
    hessian_sq_continuousOn S hS hg hsd' (htime.trans (Icc_subset_Icc le_rfl hTb))
      hcarrier u hu
  have hHc : ContinuousOn H₂ (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg (has.trans_lt (hsd'.trans hdT)) hTb p
      htime h hhc
  have hFc : ContinuousOn F (Icc s d) := by
    apply hK.continuousOn_conjugate_moving_integral hg (has.trans_lt (hsd'.trans hdT)) hTb p
      htime (fun t x => |q t x - Q t|)
    exact (hqc.sub (hQc.comp continuousOn_fst (fun z hz => hz.1))).abs
  have hQ0 (t : ℝ) : 0 ≤ Q t := integral_nonneg (fun x => normGradSqFun_nonneg _ _ _)
  have hH0 (t : ℝ) : 0 ≤ H₂ t := integral_nonneg (fun x => normSq0S_nonneg _ _ _ _)
  have hpoint (t : ℝ) (ht : t ∈ Icc s d) : F t ≤
      4 * Real.sqrt (2 * (T - s)) * (Real.sqrt (H₂ t) * Real.sqrt (Q t)) := by
    have hut : ContMDiff I 𝓘(ℝ) ∞ (u t) := contMDiffOn_univ.mp
      (hu.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ _ => ⟨ht, mem_univ _⟩))
    have hSR (r : ℝ) (hr : r ∈ Ioo t T) (x : M) (v : TangentSpace I x) :
        -2 * ricciTensor (S.base.metric r) x v v ≤
          deriv (fun t' => (S.base.metric t').inner x v v) r := by
      have hd := metricDerivAt S hS ⟨r, hflow ⟨(has.trans ht.1).trans_lt hr.1, hr.2⟩⟩ x v v
      change HasDerivAt _ (-2 * metricRicciAt (S.base.metric r) x (vec2 v v)) r at hd
      simpa only [metricRicciAt_apply_eq_ricciTensor, SolutionOn.family_metric] using hd.deriv.ge
    have hb := integral_gradient_sq_fluctuation_le_sqrt_energies hK hg (has.trans ht.1)
      (ht.2.trans_lt hdT) hTb hut hSR p
    change F t ≤ 4 * Real.sqrt (2 * (T - t) * H₂ t) * Real.sqrt (Q t) at hb
    rw [Real.sqrt_mul (mul_nonneg (by norm_num) (sub_nonneg.mpr (ht.2.trans hdT.le)))] at hb
    apply hb.trans
    calc
      _ ≤ 4 * (Real.sqrt (2 * (T - s)) * Real.sqrt (H₂ t)) * Real.sqrt (Q t) := by
        gcongr
        exact ht.1
      _ = _ := by ring
  have hGi : IntervalIntegrable (fun t => Real.sqrt (H₂ t) * Real.sqrt (Q t)) volume s d := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le hsd, Pi.mul_def] using hHc.sqrt.mul hQc.sqrt
  have hFi : IntervalIntegrable F volume s d := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le hsd] using hFc
  have hcs := integral_sqrt_mul_sqrt_le (μ := volume.restrict (Icc s d))
    hHc.integrableOn_Icc hQc.integrableOn_Icc hH0 hQ0
  simp only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hsd] at hcs
  refine ⟨hFc.integrableOn_Icc, ?_⟩
  calc
    _ ≤ ∫ t in s..d, 4 * Real.sqrt (2 * (T - s)) *
        (Real.sqrt (H₂ t) * Real.sqrt (Q t)) :=
      intervalIntegral.integral_mono_on hsd hFi (hGi.const_mul _) hpoint
    _ = 4 * Real.sqrt (2 * (T - s)) *
        ∫ t in s..d, Real.sqrt (H₂ t) * Real.sqrt (Q t) :=
      intervalIntegral.integral_const_mul _ _
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hcs
        (show 0 ≤ 4 * Real.sqrt (2 * (T - s)) by positivity)

/-- A Hessian-energy budget and the paper's weighted gradient fourth moment
give a fluctuation bound uniform over all subintervals with backward time at
most `L`. In particular the bound tends to zero with the Hessian budget. -/
theorem gradient_sq_fluctuation_time_le_of_fourth_moment
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s d T L δ A : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (hcarrier : Icc s d ⊆ J.carrier) (p : M) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (hL : T - s ≤ L)
    (hδ : (∫ t in s..d, ∫ x, normSq0S (S.base.metric t) x 2
      (hessTensorAt (S.base.metric t) (u t) x)
      ∂conjugateKernelMeasure S.base.metric K T p t) ≤ δ)
    (hA : (∫ t in s..d, ∫ x, (T - t)⁻¹ * (normGradSqFun (S.base.metric t) (u t) x) ^ 2
      ∂conjugateKernelMeasure S.base.metric K T p t) ≤ A) :
    let ν := fun t => conjugateKernelMeasure S.base.metric K T p t
    let q := fun t => normGradSqFun (S.base.metric t) (u t)
    (∫ t in s..d, ∫ x, |q t x - ∫ y, q t y ∂ν t| ∂ν t) ≤
      4 * Real.sqrt (2 * L) * Real.sqrt δ * Real.sqrt (L * (1 + A)) := by
  have hA0 : 0 ≤ A := (intervalIntegral.integral_nonneg hsd (fun t ht =>
    integral_nonneg (fun x => mul_nonneg
      (inv_nonneg.mpr (sub_nonneg.mpr (ht.2.trans hdT.le))) (sq_nonneg _)))).trans hA
  have hQ := integral_gradient_sq_le_of_weighted_fourth_moment hK hg has hsd hdT hTb u hu p hA
  have hQ' : (∫ t in s..d, ∫ x, normGradSqFun (S.base.metric t) (u t) x
      ∂conjugateKernelMeasure S.base.metric K T p t) ≤ L * (1 + A) := by
    apply hQ.trans
    have hmul := mul_le_mul_of_nonneg_right hL hA0
    have hlen : d - s ≤ L := (sub_le_sub_right hdT.le s).trans hL
    nlinarith
  apply (gradient_sq_fluctuation_time_integrable_and_le S hS hflow hg hK has hsd hdT hTb
    hcarrier p u hu).2.trans
  gcongr

end DifferentialGeometry.PDE.RicciFlow
