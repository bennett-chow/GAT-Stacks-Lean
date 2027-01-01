/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.Nash
import RicciFlow.Bamler.Score.Fisher
import RicciFlow.Analysis.Integration.SmoothParameterDerivativeWithin
import RicciFlow.Analysis.Heat.Evolving.IntervalKernel
import RicciFlow.Geometry.Flow.RicciFlow.Interval

/-!
# The Nash heat operator within the actual time domain

The fixed-reference entropy of the same supplied kernel has an actual
within-time derivative on its closed later-time slab, including its terminal
face. The exact Fisher trace identity gives both heat-operator bounds on a
super Ricci flow. Actual Ricci geometry supplies every analytic input in the
original-interval wrapper.

This supplies the heat-operator part of Bamler I, arXiv:2008.07093v3,
Theorem 5.9. At an included upper time face the derivative is explicitly
one-sided. At interior times it is the ordinary derivative. No value or
regularity beyond the admitted time interval is asserted, and the entropy
reference diagonal remains excluded.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Score

namespace RicciFlow.Bamler.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

include I in
omit [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] in
private theorem compactSecondCountable : SecondCountableTopology M := by
  let : SecondCountableTopology H := I.secondCountableTopology
  exact ChartedSpace.secondCountable_of_sigmaCompact H M

private local instance volumeFinite (g : ℝ → SmoothRiemannianMetric I M) (s : ℝ) :
    IsFiniteMeasure (sliceVolume g s) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g s)

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
private theorem heat_entropy_residualWithin
    (g : SmoothRiemannianMetric I M) (w : ℝ → M → ℝ) {r : ℝ} {U : Set ℝ}
    (hU : UniqueDiffWithinAt ℝ U r) (hw : ContMDiff I 𝓘(ℝ, ℝ) ∞ (w r))
    (y : M) (hpos : 0 < w r y)
    (hforward : HasDerivWithinAt (fun t => w t y)
      (laplacian (LeviCivita g) g (w r) y) U r) :
    derivWithin (fun t => w t y * Real.log (w t y)) U r -
      laplacian (LeviCivita g) g (fun z => w r z * Real.log (w r z)) y =
        -(g.inner y (gradientFun g (w r) y) (gradientFun g (w r) y) / w r y) := by
  have hphi : ∀ᶠ z in 𝓝 (w r y),
      DifferentiableAt ℝ (fun v => v * Real.log v) z := by
    filter_upwards [eventually_ne_nhds hpos.ne'] with z hz
    exact (Real.hasDerivAt_mul_log hz).differentiableAt
  have hdphi : HasDerivAt (deriv (fun v => v * Real.log v)) (1 / w r y) (w r y) := by
    simp only [one_div]
    apply ((Real.hasDerivAt_log hpos.ne').add_const 1).congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds hpos.ne'] with z hz
    exact Real.deriv_mul_log hz
  have hlap := laplacian_comp_of_eventually_differentiable
    (LeviCivita g) g hphi hdphi.differentiableAt
    (Eventually.of_forall (hw.mdifferentiable (by simp)))
    ((gradientFun_smooth g hw).mdifferentiable (by simp) y)
  have ht := (Real.hasDerivAt_mul_log hpos.ne').comp_hasDerivWithinAt r hforward
  simp only [Function.comp_def] at ht
  rw [ht.derivWithin hU, hlap, Real.deriv_mul_log hpos.ne', hdphi.deriv]
  ring

variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}

omit [I.Boundaryless] in
private theorem kernel_entropy_time_smooth_Ioc
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (x : M) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => K x q.1 q.2 s * Real.log (K x q.1 q.2 s))
      (Ioc s b ×ˢ univ) := by
  have hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => K x q.1 q.2 s) (Ioc s b ×ˢ univ) :=
    hK.smooth.contMDiffOn.comp
      ((contMDiffOn_fst.prodMk contMDiffOn_const).prodMk
        (contMDiffOn_const.prodMk contMDiffOn_snd))
      (fun q hq => ⟨has, hq.1.1, hq.1.2⟩)
  exact hk.mul (hk.log (fun q hq =>
    (hK.positive s q.1 has hq.1.1 hq.1.2 x q.2).ne'))

omit [I.Boundaryless] in
private theorem kernel_entropy_spatial_smooth
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b) :
    ContMDiff (I.prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : M × M => K q.1 t q.2 s * Real.log (K q.1 t q.2 s)) := by
  have hk := hK.smooth.contMDiff_spatial has hst htb
  apply hk.mul
  intro q
  exact (Real.contDiffAt_log.mpr (hK.positive s t has hst htb q.1 q.2).ne').comp_contMDiffAt
    (f := fun q : M × M => K q.1 t q.2 s) (x := q) hk.contMDiffAt

private theorem kernel_entropy_residualWithin
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (x : M) :
    derivWithin (fun r => ∫ y, K x r y s * Real.log (K x r y s) ∂sliceVolume g s)
        (Icc s b) t -
      laplacian (LeviCivita (g t)) (g t)
        (fun z => ∫ y, K z t y s * Real.log (K z t y s) ∂sliceVolume g s) x =
      -(∫ y, (g t).inner x
        (gradientFun (g t) (fun z => Real.log (K z t y s)) x)
        (gradientFun (g t) (fun z => Real.log (K z t y s)) x)
        ∂conjugateKernelMeasure g K t x s) := by
  let : SecondCountableTopology M := compactSecondCountable (I := I)
  have hU := uniqueDiffOn_Icc (hst.trans_le htb) t ⟨hst.le, htb⟩
  have ht := RicciFlow.Analysis.hasDerivWithinAt_integral_of_contMDiffOn_Ioc
    (sliceVolume g s) _ (kernel_entropy_time_smooth_Ioc hK has x) hst htb
  have hl := laplacian_integral_smooth (g t) (sliceVolume g s) _
    (kernel_entropy_spatial_smooth hK has hst htb) x
  have hpoint (y : M) := heat_entropy_residualWithin (g t) (fun r z => K z r y s) hU
    ((hK.smooth.contMDiff_spatial has hst htb).comp
      (contMDiff_id.prodMk contMDiff_const)) x (hK.positive s t has hst htb x y)
    (hK.forward s t has hst htb x y)
  have hd : Integrable
      (fun y => derivWithin (fun r => K x r y s * Real.log (K x r y s)) (Icc s b) t)
      (sliceVolume g s) := by
    have hj := RicciFlow.Analysis.contMDiffOn_derivWithin_time (uniqueDiffOn_Ioc s b)
      (kernel_entropy_time_smooth_Ioc hK has x)
    have hc : Continuous
        (fun y => derivWithin (fun r => K x r y s * Real.log (K x r y s)) (Ioc s b) t) := by
      apply continuousOn_univ.mp
      exact hj.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        (fun y hy => ⟨⟨hst, htb⟩, hy⟩)
    have heq : Ioc s b =ᶠ[𝓝 t] Icc s b := by
      filter_upwards [Ioi_mem_nhds hst] with r hr
      exact propext ⟨fun h => ⟨h.1.le, h.2⟩, fun h => ⟨hr, h.2⟩⟩
    apply (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).congr
    filter_upwards with y
    exact derivWithin_congr_set heq
  rw [ht.derivWithin hU, hl.2, ← integral_sub hd hl.1]
  simp_rw [hpoint]
  rw [integral_neg, conjugateKernelMeasure_of_lt g K hst]
  congr 1
  have hc : Continuous (fun y => K x t y s) :=
    (hK.smooth.contMDiff_spatial has hst htb).continuous.comp
      (continuous_const.prodMk continuous_id)
  rw [integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal (by simp)]
  apply integral_congr_ae
  filter_upwards with y
  simp only [ENNReal.toReal_ofReal (hK.positive s t has hst htb x y).le, smul_eq_mul]
  exact norm_gradient_sq_div_eq_mul_log (g t)
    (((hK.smooth.contMDiff_spatial has hst htb).comp
      (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp) x)
    (hK.positive s t has hst htb x y).ne'

/-- The actual fixed-reference Nash entropy has its Fisher-trace time
derivative within the original closed slab, including terminal time. -/
theorem pointedNashEntropy_hasDerivWithinAt_time
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (x : M) :
    HasDerivWithinAt (fun r => pointedNashEntropy g K s r x)
      (laplacian (LeviCivita (g t)) (g t) (pointedNashEntropy g K s t) x +
        (kernelFisherTrace hK has hst htb x - (Module.finrank ℝ E : ℝ)) / (2 * (t - s)))
      (Icc s b) t := by
  let : SecondCountableTopology M := compactSecondCountable (I := I)
  let f : ℝ → M → ℝ := fun r z => ∫ y, K z r y s * Real.log (K z r y s) ∂sliceVolume g s
  have hfd := RicciFlow.Analysis.hasDerivWithinAt_integral_of_contMDiffOn_Ioc
    (sliceVolume g s) _ (kernel_entropy_time_smooth_Ioc hK has x) hst htb
  have hfs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (f t) := by
    simpa only [one_smul] using
      (kernel_entropy_spatial_smooth hK has hst htb).integral_smul_continuous
        (sliceVolume g s) _ (fun _ => (1 : ℝ)) continuous_const
  have hlog : HasDerivAt (fun r => Real.log (4 * Real.pi * (r - s))) (1 / (t - s)) t := by
    have hd := ((hasDerivAt_id t).sub_const s).const_mul (4 * Real.pi)
    have hh := hd.log (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
      (sub_pos.mpr hst).ne')
    convert hh using 1
    · rfl
    · dsimp only [id]
      field_simp
  have hn := (hfd.neg.sub
    (hlog.hasDerivWithinAt.const_mul ((Module.finrank ℝ E : ℝ) / 2))).sub_const
      ((Module.finrank ℝ E : ℝ) / 2)
  have hlap : laplacian (LeviCivita (g t)) (g t) (pointedNashEntropy g K s t) x =
      -laplacian (LeviCivita (g t)) (g t) (f t) x := by
    unfold pointedNashEntropy
    rw [laplacian_sub_const _ _ _ ((hfs.neg.sub_const _).mdifferentiable (by simp)) x]
    rw [laplacian_sub_const _ _ _ (hfs.neg.mdifferentiable (by simp)) x]
    have hh := laplacian_const_smul (LeviCivita (g t)) (g t) (-1)
      (hfs.mdifferentiable (by simp))
      ((gradientFun_smooth (g t) hfs).mdifferentiable (by simp) x)
    have he : (-1 : ℝ) • f t = (fun z => -f t z) := by
      funext z
      simp only [Pi.smul_apply, smul_eq_mul, neg_one_mul]
    rw [he] at hh
    simpa only [neg_one_mul] using hh
  change HasDerivWithinAt (fun r => pointedNashEntropy g K s r x) _ (Icc s b) t at hn
  apply hn.congr_deriv
  rw [hlap, kernelFisherTrace_eq_integral]
  have hres := kernel_entropy_residualWithin hK has hst htb x
  change derivWithin (fun r => f r x) (Icc s b) t -
    laplacian (LeviCivita (g t)) (g t) (f t) x = _ at hres
  rw [hfd.derivWithin (uniqueDiffOn_Icc (hst.trans_le htb) t ⟨hst.le, htb⟩)] at hres
  dsimp only [f] at hres
  have hgap : t - s ≠ 0 := (sub_pos.mpr hst).ne'
  field_simp
  nlinarith

/-- The actual Nash heat operator within the admitted slab is exactly the
normalized Fisher trace deficit. No metric evolution law is required. -/
theorem pointedNashEntropy_heatOperatorWithin_eq_fisherTrace
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (x : M) :
    derivWithin (fun r => pointedNashEntropy g K s r x) (Icc s b) t -
      laplacian (LeviCivita (g t)) (g t) (pointedNashEntropy g K s t) x =
      (kernelFisherTrace hK has hst htb x - (Module.finrank ℝ E : ℝ)) / (2 * (t - s)) := by
  rw [(pointedNashEntropy_hasDerivWithinAt_time hK has hst htb x).derivWithin
    (uniqueDiffOn_Icc (hst.trans_le htb) t ⟨hst.le, htb⟩)]
  ring

/-- The dimensional lower bound and super-Ricci upper bound hold through the
terminal face, without a scalar-curvature bound or a positive-dimension premise. -/
theorem pointedNashEntropy_heatOperatorWithin_bounds
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hSR : ∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun u => (g u).inner y V V) q)
    (x : M) :
    derivWithin (fun r => pointedNashEntropy g K s r x) (Icc s b) t -
      laplacian (LeviCivita (g t)) (g t) (pointedNashEntropy g K s t) x ∈
        Icc (-(Module.finrank ℝ E : ℝ) / (2 * (t - s))) 0 := by
  rw [pointedNashEntropy_heatOperatorWithin_eq_fisherTrace hK has hst htb]
  have hf : 0 ≤ kernelFisherTrace hK has hst htb x := by
    rw [kernelFisherTrace_eq_integral]
    exact mul_nonneg (by positivity)
      (integral_nonneg (fun y => metric_inner_self_nonneg _ _ _))
  let A : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
    (metricFlatEquiv (g t) x).symm.toLinearMap.comp (kernelFisherForm hK has hst htb x)
  have hp (v : TangentSpace I x) : (g t).inner x (A v) v =
      kernelFisherForm hK has hst htb x v v := by
    change metricFlatEquiv (g t) x ((metricFlatEquiv (g t) x).symm
      (kernelFisherForm hK has hst htb x v)) v = _
    rw [LinearEquiv.apply_symm_apply]
  have hh := linearMap_trace_nonneg_of_metric_inner_apply_self_nonneg
    (g t) x (LinearMap.id - A) (fun v => by
      simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sub, sub_apply, hp]
      exact sub_nonneg.mpr (kernelFisherForm_le_metric hK hg has hst htb hSR x v))
  rw [map_sub, LinearMap.trace_id] at hh
  change 0 ≤ (Module.finrank ℝ E : ℝ) - kernelFisherTrace hK has hst htb x at hh
  exact ⟨div_le_div_of_nonneg_right (by linarith) (by positivity),
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)⟩

/-- The original Ricci-flow time domain supplies both Nash heat-operator
bounds for the same original kernel. The upper time face is included by an
actual within derivative; no analytic estimate is an extra input. -/
theorem pointedNashEntropy_heatOperatorWithin_bounds_on
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K)
    {s t b : ℝ} (hst : s < t) (htb : t ≤ b) (hwindow : Icc s b ⊆ J) (x : M) :
    derivWithin (fun r => pointedNashEntropy g K s r x) (Icc s b) t -
      laplacian (LeviCivita (g t)) (g t) (pointedNashEntropy g K s t) x ∈
        Icc (-(Module.finrank ℝ E : ℝ) / (2 * (t - s))) 0 := by
  have hk : IsEvolvingHeatKernel g s b K := hK s b (hst.trans_le htb) hwindow
  have hg : MetricFamilyLocallySmoothOn g s b :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hwindow
  have hSR : ∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun u => (g u).inner y V V) q := by
    intro q hq y V
    have hqsb : q ∈ Icc s b := ⟨hq.1.le, hq.2.le.trans htb⟩
    have hd := ((hflow.mono hwindow).equation q hqsb y V V).hasDerivAt
      (Icc_mem_nhds hq.1 (hq.2.trans_le htb))
    exact hd.deriv.ge
  exact pointedNashEntropy_heatOperatorWithin_bounds hk hg le_rfl hst htb hSR x

end RicciFlow.Bamler.Entropy
