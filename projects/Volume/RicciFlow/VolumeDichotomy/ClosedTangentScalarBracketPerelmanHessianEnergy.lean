/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketWeightedBochner
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketPerelmanMeasure
import RicciFlow.Geometry.Operator.Hessian.NormContinuity
import RicciFlow.Bamler.Entropy.PointedScalarSolitonRegularity
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity

/-! # The actual source Perelman-weighted Hessian energy of an arbitrary heat test

All densities and moments use the same original closed kernel and pole. The
integrated bound is paid by the literal initial weighted gradient integral,
not an assumed common cost. The test is smooth relative to its closed band;
no extension of the test through either time endpoint is required.
-/
noncomputable section
open Set Filter Bundle MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Integral.Measure RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Geometry.Operator _root_.RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem actual_hessian_moment_integrable
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b t T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hat : a ≤ t) (htT : t < T) (hTb : T ≤ b)
    (p : M) (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (Φ : ℝ → ℝ) (hΦ : Continuous Φ) :
    Integrable (fun x => Φ (perelmanDifferentialBracket (g t) (T-t)
      (kernelPotential g K t T p) x)*normSq0S (g t) x 2 (hessTensorAt (g t) u x))
      (conjugateKernelMeasure g K T p t) := by
  let : IsProbabilityMeasure (conjugateKernelMeasure g K T p t) :=
    hK.isProbabilityMeasure_conjugate hat htT.le hTb p
  have hf := kernelPotential_contMDiff hK hat htT hTb p
  have hw := (perelmanDifferentialBracket_contMDiff (g t) (T-t) hf).continuous
  have hc := (hΦ.comp hw).mul (normSq_hessTensorAt_contMDiff (g t) hu).continuous
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The actual same-kernel weight supplies every adjoint premise of weighted
Bochner, and its spatial moment is genuinely integrable. -/
theorem closedTangent_actual_perelman_weighted_bochner
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b c d t T : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hac : a ≤ c) (hdT : d < T) (hTb : T ≤ b) (ht : t ∈ Ioo c d)
    (p : M) (W : ℝ) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Ioo c d ×ˢ univ))
    (hheat : ∀ y, HasDerivAt (fun r => u r y) (sliceLaplacian S.base.metric t (u t) y) t) :
    let g := S.base.metric
    let ν (r : ℝ) := conjugateKernelMeasure g K T p r
    let w (r : ℝ) (x : M) := perelmanDifferentialBracket (g r) (T-r)
      (kernelPotential g K r T p) x
    let F (r : ℝ) := ∫ x, normGradSqFun (g r) (u r) x*
      closedTangentPerelmanSignedWeight S K T p W r x ∂riemannianVolumeMeasure I M (g r)
    Integrable (fun x => (|W|-w t x)*normSq0S (g t) x 2 (hessTensorAt (g t) (u t) x)) (ν t) ∧
      HasDerivAt F (deriv F t) t ∧
      2*(∫ x, (|W|-w t x)*normSq0S (g t) x 2 (hessTensorAt (g t) (u t) x) ∂ν t) ≤ deriv F t := by
  intro g ν w F
  have hsub : Ioo c d ⊆ Ioo a T := fun r hr => ⟨hac.trans_lt hr.1,hr.2.trans hdT⟩
  have hz := (closedTangent_perelman_weight_joint_smooth S hg hK hTb p W).mono
    (prod_mono hsub Subset.rfl)
  have hh := closedTangent_signed_adjoint_weighted_bochner S hS hg hac (hdT.le.trans hTb)
    (hsub.trans hflow) u (closedTangentPerelmanSignedWeight S K T p W) hu hz ht hheat
    (fun x => closedTangent_perelman_weight_adjoint_nonpos S hS hflow hg hK hTb (hsub ht) p W x)
  have hut : ContMDiff I 𝓘(ℝ) ∞ (u t) := hu.comp_contMDiff
    (f := fun x : M => (t,x)) (contMDiff_const.prodMk contMDiff_id)
    (fun _ => ⟨ht,mem_univ _⟩)
  have hi := actual_hessian_moment_integrable hK (hsub ht).1.le (hsub ht).2 hTb p
    (u t) hut (fun z => |W|-z) (continuous_const.sub continuous_id)
  refine ⟨hi,hh.2.1,?_⟩
  have bound := hh.2.2
  change 2*(∫ x, -closedTangentPerelmanSignedWeight S K T p W t x*
    normSq0S (g t) x 2 (hessTensorAt (g t) (u t) x)
      ∂riemannianVolumeMeasure I M (g t)) ≤ deriv F t at bound
  rw [closedTangent_perelman_negative_weight_integral_eq_conjugate S hK
    (hsub ht).1.le (hsub ht).2 hTb p W] at bound
  exact bound

/-- Every continuous profile of the actual scalar bracket times the test
Hessian square has continuous, integrable source moments on a closed band. -/
theorem closedTangent_bracket_hessian_moment_regular
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b c d T : ℝ} (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hac : a ≤ c) (hcd : c < d) (hdT : d < T) (hTb : T ≤ b)
    (hcarrier : Icc c d ⊆ J.carrier) (p : M) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc c d ×ˢ univ))
    (Φ : ℝ → ℝ) (hΦ : Continuous Φ) :
    let g := S.base.metric
    let w (r : ℝ) (x : M) := perelmanDifferentialBracket (g r) (T-r)
      (kernelPotential g K r T p) x
    let A (r : ℝ) (x : M) := Φ (w r x)*normSq0S (g r) x 2 (hessTensorAt (g r) (u r) x)
    (∀ r ∈ Icc c d, Integrable (A r) (conjugateKernelMeasure g K T p r)) ∧
      ContinuousOn (fun r => ∫ x, A r x ∂conjugateKernelMeasure g K T p r) (Icc c d) := by
  intro g w A
  have htime : Icc c d ⊆ Icc a T := fun r hr => ⟨hac.trans hr.1,hr.2.trans hdT.le⟩
  have hm := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hHess := hessTensorAt_normSq_family_continuousOn g (uniqueDiffOn_Icc hcd) hm
    (hS.smoothMetric.metricTensor_cont.mono hcarrier) u hu
  have hw := (kernelPotential_bracket_contMDiffOn_closed_band hK hg hac hdT hTb p).continuousOn
  have hAc : ContinuousOn (Function.uncurry A) (Icc c d ×ˢ univ) :=
    (hΦ.comp_continuousOn hw).mul hHess
  refine ⟨?_,hK.continuousOn_conjugate_moving_integral hg
    (hac.trans_lt (hcd.trans hdT)) hTb p htime A hAc⟩
  intro r hr
  have hur : ContMDiff I 𝓘(ℝ) ∞ (u r) := hu.comp_contMDiff
    (f := fun x : M => (r,x)) (contMDiff_const.prodMk contMDiff_id)
    (fun _ => ⟨hr,mem_univ _⟩)
  exact actual_hessian_moment_integrable hK (htime hr).1 (hr.2.trans_lt hdT) hTb p
    (u r) hur Φ hΦ

/-- The actual source weighted Hessian cost is paid entirely at the initial
row. Both endpoint times are retained, without endpoint heat equations. -/
theorem closedTangent_perelman_weighted_hessian_energy [NeZero (Module.finrank ℝ E)]
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b c d T : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hac : a ≤ c) (hcd : c ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (hcarrier : Icc c d ⊆ J.carrier) (p : M) (W : ℝ) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc c d ×ˢ univ))
    (hheat : ∀ r ∈ Ioo c d, ∀ y,
      HasDerivAt (fun q => u q y) (sliceLaplacian S.base.metric r (u r) y) r) :
    let g := S.base.metric
    let ν (r : ℝ) := conjugateKernelMeasure g K T p r
    let w (r : ℝ) (x : M) := perelmanDifferentialBracket (g r) (T-r)
      (kernelPotential g K r T p) x
    let R (r : ℝ) := ∫ x, (|W|-w r x)*normSq0S (g r) x 2 (hessTensorAt (g r) (u r) x) ∂ν r
    IntegrableOn R (Icc c d) ∧
      2*(∫ r in c..d, R r) ≤ ∫ x, (|W|-w c x)*normGradSqFun (g c) (u c) x ∂ν c := by
  intro g ν w R
  rcases hcd.eq_or_lt with same | strict
  · subst d
    refine ⟨by simp [IntegrableOn],?_⟩
    simp only [intervalIntegral.integral_same,mul_zero]
    apply integral_nonneg
    intro x
    have hw := kernel_perelmanDifferentialBracket_nonpos S hS hflow hg hK hac hdT hTb p x
    exact mul_nonneg (sub_nonneg.mpr (hw.trans (abs_nonneg W))) (normGradSqFun_nonneg (g c) (u c) x)
  have htime : Icc c d ⊆ Icc a T := fun r hr => ⟨hac.trans hr.1,hr.2.trans hdT.le⟩
  have hsub : Ioo c d ⊆ Ioo a T := fun r hr => ⟨hac.trans_lt hr.1,hr.2.trans hdT⟩
  have hm := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hRc := (closedTangent_bracket_hessian_moment_regular S hS hg hK hac strict hdT hTb
    hcarrier p u hu (fun z => |W|-z) (continuous_const.sub continuous_id)).2
  have hRi : IntegrableOn R (Icc c d) := hRc.integrableOn_Icc
  let F (r : ℝ) := ∫ x, normGradSqFun (g r) (u r) x*
    closedTangentPerelmanSignedWeight S K T p W r x ∂riemannianVolumeMeasure I M (g r)
  have hw := (kernelPotential_bracket_contMDiffOn_closed_band hK hg hac hdT hTb p).continuousOn
  have hQ := (contMDiffOn_gradient_energy_of_joint_metric_within_normed g hm hu).continuousOn
  have hFcν : ContinuousOn (fun r => ∫ x, (w r x-|W|)*normGradSqFun (g r) (u r) x ∂ν r)
      (Icc c d) := hK.continuousOn_conjugate_moving_integral hg
    (hac.trans_lt (strict.trans hdT)) hTb p htime _ ((hw.sub continuousOn_const).mul hQ)
  have agree (r : ℝ) (hr : r ∈ Icc c d) :
      F r = ∫ x, (w r x-|W|)*normGradSqFun (g r) (u r) x ∂ν r :=
    closedTangent_perelman_signed_weight_integral_eq_conjugate S hK (htime hr).1
      (hr.2.trans_lt hdT) hTb p W _
  have hFc : ContinuousOn F (Icc c d) := hFcν.congr agree
  have hd (r : ℝ) (hr : r ∈ Ioo c d) : HasDerivAt F (deriv F r) r ∧ 2*R r ≤ deriv F r := by
    have hh := closedTangent_actual_perelman_weighted_bochner S hS hflow hg hK hac hdT hTb hr
      p W u (hu.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)) (hheat r hr)
    exact hh.2
  have bound := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le strict.le hFc
    (fun r hr => (hd r hr).1.hasDerivWithinAt) (hRi.const_mul 2) (fun r hr => (hd r hr).2)
  rw [intervalIntegral.integral_const_mul] at bound
  have hFd : F d ≤ 0 := integral_nonpos (fun x => mul_nonpos_of_nonneg_of_nonpos
    (normGradSqFun_nonneg (g d) (u d) x)
    (closedTangent_perelman_weight_nonpos S hS hflow hg hK (htime (right_mem_Icc.mpr strict.le)).1
      hdT hTb p W x))
  have initial : -F c = ∫ x, (|W|-w c x)*normGradSqFun (g c) (u c) x ∂ν c := by
    rw [agree c (left_mem_Icc.mpr strict.le),← integral_neg]
    apply integral_congr_ae
    filter_upwards with x
    ring
  refine ⟨hRi,?_⟩
  apply le_trans bound
  rw [← initial]
  linarith only [hFd]

/-- The literal scalar-defect Hessian cost has the same initial-row bound.
All spatial integrability and physical-time integrability are conclusions. -/
theorem closedTangent_scalar_defect_hessian_energy [NeZero (Module.finrank ℝ E)]
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b c d T : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hac : a ≤ c) (hcd : c ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (hcarrier : Icc c d ⊆ J.carrier) (p : M) (W : ℝ) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc c d ×ˢ univ))
    (hheat : ∀ r ∈ Ioo c d, ∀ y,
      HasDerivAt (fun q => u q y) (sliceLaplacian S.base.metric r (u r) y) r) :
    let g := S.base.metric
    let ν (r : ℝ) := conjugateKernelMeasure g K T p r
    let w (r : ℝ) (x : M) := perelmanDifferentialBracket (g r) (T-r)
      (kernelPotential g K r T p) x
    let A (r : ℝ) (x : M) := |W-w r x| * normSq0S (g r) x 2 (hessTensorAt (g r) (u r) x)
    (∀ r ∈ Icc c d, Integrable (A r) (ν r)) ∧
      IntegrableOn (fun r => ∫ x, A r x ∂ν r) (Icc c d) ∧
      2*(∫ r in c..d, ∫ x, A r x ∂ν r) ≤
        ∫ x, (|W|-w c x)*normGradSqFun (g c) (u c) x ∂ν c := by
  intro g ν w A
  have space (r : ℝ) (hr : r ∈ Icc c d) : Integrable (A r) (ν r) := by
    have hur : ContMDiff I 𝓘(ℝ) ∞ (u r) := hu.comp_contMDiff
      (f := fun x : M => (r,x)) (contMDiff_const.prodMk contMDiff_id)
      (fun _ => ⟨hr,mem_univ _⟩)
    exact actual_hessian_moment_integrable hK (hac.trans hr.1) (hr.2.trans_lt hdT) hTb p
      (u r) hur (fun z => |W-z|) (continuous_const.sub continuous_id).abs
  have base := closedTangent_perelman_weighted_hessian_energy S hS hflow hg hK
    hac hcd hdT hTb hcarrier p W u hu hheat
  refine ⟨space,?_⟩
  rcases hcd.eq_or_lt with same | strict
  · subst d
    refine ⟨by simp [IntegrableOn],?_⟩
    simpa only [intervalIntegral.integral_same,mul_zero] using base.2
  have regE := closedTangent_bracket_hessian_moment_regular S hS hg hK hac strict hdT hTb
    hcarrier p u hu (fun z => |W-z|) (continuous_const.sub continuous_id).abs
  have regR := closedTangent_bracket_hessian_moment_regular S hS hg hK hac strict hdT hTb
    hcarrier p u hu (fun z => |W|-z) (continuous_const.sub continuous_id)
  have hei : IntegrableOn (fun r => ∫ x, A r x ∂ν r) (Icc c d) := regE.2.integrableOn_Icc
  have point (r : ℝ) (hr : r ∈ Icc c d) : (∫ x, A r x ∂ν r) ≤
      ∫ x, (|W|-w r x)*normSq0S (g r) x 2 (hessTensorAt (g r) (u r) x) ∂ν r := by
    apply integral_mono (regE.1 r hr) (regR.1 r hr)
    intro x
    have hw := kernel_perelmanDifferentialBracket_nonpos S hS hflow hg hK (hac.trans hr.1)
      (hr.2.trans_lt hdT) hTb p x
    change w r x ≤ 0 at hw
    have bound := abs_sub_le W 0 (w r x)
    simp only [sub_zero,zero_sub,abs_neg,abs_of_nonpos hw] at bound
    have bound' : |W-w r x| ≤ |W|-w r x := by linarith only [bound]
    exact mul_le_mul_of_nonneg_right bound'
      (normSq0S_nonneg (g r) x 2 (hessTensorAt (g r) (u r) x))
  have time := intervalIntegral.integral_mono_on strict.le
    ((intervalIntegrable_iff_integrableOn_Icc_of_le strict.le).mpr hei)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le strict.le).mpr base.1) point
  exact ⟨hei,(mul_le_mul_of_nonneg_left time (by norm_num : (0 : ℝ) ≤ 2)).trans base.2⟩

end RicciFlow.VolumeDichotomy
