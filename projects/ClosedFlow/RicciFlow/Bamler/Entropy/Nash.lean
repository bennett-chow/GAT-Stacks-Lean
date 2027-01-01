/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Score.Trace
import RicciFlow.Analysis.Heat.Evolving.KernelRegularity
import RicciFlow.Geometry.Operator.Laplacian.Integral
import RicciFlow.Analysis.Integration.SmoothParameterDerivative
import RicciFlow.Geometry.Operator.HeatInformation
import RicciFlow.Analysis.Parabolic.AdjointEntropy
/-!
# Pointed Nash entropy and the exact Fisher trace identity

EntropyRevision iteration136, lem:nash-trace-general. The same supplied kernel
produces the normalized fixed-reference entropy and its source Fisher trace.
No Ricci or super-Ricci evolution equation, Perelman law, or existence construction
is assumed. Time derivatives are interior; no off-slab extension is used.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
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
private theorem heat_entropy_residual
    (g : SmoothRiemannianMetric I M) (w : ℝ → M → ℝ) {r : ℝ}
    (hw : ContMDiff I 𝓘(ℝ, ℝ) ∞ (w r)) (y : M) (hpos : 0 < w r y)
    (hforward : HasDerivAt (fun t => w t y) (laplacian (LeviCivita g) g (w r) y) r) :
    deriv (fun t => w t y * Real.log (w t y)) r -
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
  have ht := (Real.hasDerivAt_mul_log hpos.ne').comp r hforward
  simp only [Function.comp_def] at ht
  rw [ht.deriv, hlap,
    Real.deriv_mul_log hpos.ne', hdphi.deriv]
  ring

/-- Actual normalized fixed-reference pointed Nash entropy. -/
def pointedNashEntropy (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (s t : ℝ) (x : M) : ℝ :=
  -(∫ y, K x t y s * Real.log (K x t y s) ∂sliceVolume g s) -
    (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(t-s)) -
    (Module.finrank ℝ E : ℝ)/2

variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t < b)
include hK has hst htb

omit [I.Boundaryless] hst htb in
private theorem kernel_entropy_time_smooth (x : M) :
    ContMDiffOn (𝓘(ℝ,ℝ).prod I) 𝓘(ℝ,ℝ) ∞
      (fun q : ℝ × M => K x q.1 q.2 s * Real.log (K x q.1 q.2 s))
      (Ioo s b ×ˢ univ) := by
  have hk : ContMDiffOn (𝓘(ℝ,ℝ).prod I) 𝓘(ℝ,ℝ) ∞
      (fun q : ℝ × M => K x q.1 q.2 s) (Ioo s b ×ˢ univ) :=
    hK.smooth.contMDiffOn.comp
      ((contMDiffOn_fst.prodMk contMDiffOn_const).prodMk
        (contMDiffOn_const.prodMk contMDiffOn_snd))
      (fun q hq => ⟨has,hq.1.1,hq.1.2.le⟩)
  exact hk.mul (hk.log (fun q hq => (hK.positive s q.1 has hq.1.1 hq.1.2.le x q.2).ne'))

omit [I.Boundaryless] in
private theorem kernel_entropy_spatial_smooth :
    ContMDiff (I.prod I) 𝓘(ℝ,ℝ) ∞
      (fun q : M × M => K q.1 t q.2 s * Real.log (K q.1 t q.2 s)) := by
  have hk := hK.smooth.contMDiff_spatial has hst htb.le
  apply hk.mul
  intro q
  exact (Real.contDiffAt_log.mpr (hK.positive s t has hst htb.le q.1 q.2).ne').comp_contMDiffAt
    (f := fun q : M × M => K q.1 t q.2 s) (x := q) hk.contMDiffAt

/-- The actual raw kernel entropy has the signed Fisher-energy residual. -/
theorem kernel_entropy_residual (x : M) :
    deriv (fun r => ∫ y, K x r y s * Real.log (K x r y s) ∂sliceVolume g s) t -
      laplacian (LeviCivita (g t)) (g t)
        (fun z => ∫ y, K z t y s * Real.log (K z t y s) ∂sliceVolume g s) x =
      -(∫ y, (g t).inner x
        (gradientFun (g t) (fun z => Real.log (K z t y s)) x)
        (gradientFun (g t) (fun z => Real.log (K z t y s)) x)
        ∂conjugateKernelMeasure g K t x s) := by
  let : SecondCountableTopology M := compactSecondCountable (I := I)
  have ht := DifferentialGeometry.Analysis.hasDerivAt_integral_of_contMDiffOn
    (sliceVolume g s) isOpen_Ioo _ (kernel_entropy_time_smooth hK has x) ⟨hst,htb⟩
  have hl := laplacian_integral_smooth (g t) (sliceVolume g s) _
    (kernel_entropy_spatial_smooth hK has hst htb) x
  have hpoint (y : M) := heat_entropy_residual (g t) (fun r z => K z r y s)
    ((hK.smooth.contMDiff_spatial has hst htb.le).comp
      (contMDiff_id.prodMk contMDiff_const)) x (hK.positive s t has hst htb.le x y)
    ((hK.forward s t has hst htb.le x y).hasDerivAt (Icc_mem_nhds hst htb))
  have hd : Integrable (fun y => deriv (fun r => K x r y s * Real.log (K x r y s)) t)
      (sliceVolume g s) := by
    have hc : Continuous (fun y => deriv (fun r => K x r y s * Real.log (K x r y s)) t) := by
      rw [continuous_iff_continuousAt]
      intro y
      have h := (((kernel_entropy_time_smooth hK has x).contMDiffAt (x := (t,y))
        ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨hst,htb⟩,mem_univ y⟩)).fderiv_fst
        (m := ∞) (by simp)).continuousAt.clm_apply (continuousAt_const (y := (1 : ℝ)))
      exact h.comp (continuousAt_const.prodMk continuousAt_id)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [ht.deriv,hl.2,← integral_sub hd hl.1]
  simp_rw [hpoint]
  rw [integral_neg,conjugateKernelMeasure_of_lt g K hst]
  congr 1
  have hc : Continuous (fun y => K x t y s) :=
    (hK.smooth.contMDiff_spatial has hst htb.le).continuous.comp
      (continuous_const.prodMk continuous_id)
  rw [integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal (by simp)]
  apply integral_congr_ae
  filter_upwards with y
  simp only [ENNReal.toReal_ofReal (hK.positive s t has hst htb.le x y).le,smul_eq_mul]
  exact norm_gradient_sq_div_eq_mul_log (g t)
    (((hK.smooth.contMDiff_spatial has hst htb.le).comp
      (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp) x)
    (hK.positive s t has hst htb.le x y).ne'
end RicciFlow.Bamler.Entropy

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Score
namespace RicciFlow.Bamler.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFiniteFinish (g : ℝ → SmoothRiemannianMetric I M) (s : ℝ) :
    IsFiniteMeasure (sliceVolume g s) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g s)

/-- Actual fixed-reference Nash entropy is smooth on its open positive-gap slab. -/
theorem pointedNashEntropy_contMDiffOn
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) :
    ContMDiffOn (𝓘(ℝ,ℝ).prod I) 𝓘(ℝ,ℝ) ∞
      (fun q : ℝ × M => pointedNashEntropy g K s q.1 q.2) (Ioo s b ×ˢ univ) := by
  let : SecondCountableTopology M := compactSecondCountable (I := I)
  have hk : ContMDiffOn ((𝓘(ℝ,ℝ).prod I).prod I) 𝓘(ℝ,ℝ) ∞
      (fun q : (ℝ × M) × M => K q.1.2 q.1.1 q.2 s) ((Ioo s b ×ˢ univ) ×ˢ univ) :=
    hK.smooth.contMDiffOn.comp
      (contMDiffOn_fst.prodMk (contMDiffOn_const.prodMk contMDiffOn_snd))
      (fun q hq => ⟨has,hq.1.1.1,hq.1.1.2.le⟩)
  have he := hk.mul (hk.log (fun q hq =>
    (hK.positive s q.1.1 has hq.1.1.1 hq.1.1.2.le q.1.2 q.2).ne'))
  have hi := ContMDiffOn.integral_smul_continuous (isOpen_Ioo.prod isOpen_univ)
    (sliceVolume g s) _ he (fun _ => (1 : ℝ)) continuous_const
  simp only [one_smul] at hi
  have hl : ContMDiffOn (𝓘(ℝ,ℝ).prod I) 𝓘(ℝ,ℝ) ∞
      (fun q : ℝ × M => Real.log (4*Real.pi*(q.1-s))) (Ioo s b ×ˢ univ) := by
    apply (contMDiffOn_const.mul (contMDiffOn_fst.sub_const s)).log
    intro q hq
    exact (mul_pos (mul_pos (by norm_num) Real.pi_pos) (sub_pos.mpr hq.1.1)).ne'
  exact ((hi.neg.sub (contMDiffOn_const.mul hl)).sub_const _)

/-- The exact Nash trace identity for the same supplied kernel, with no Ricci-flow
or super-Ricci equation. The time derivative is taken at an interior later time. -/
theorem pointedNashEntropy_heatOperator_eq_fisherTrace
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t < b)
    (x : M) :
    deriv (fun r => pointedNashEntropy g K s r x) t -
      laplacian (LeviCivita (g t)) (g t) (pointedNashEntropy g K s t) x =
      (kernelFisherTrace hK has hst htb.le x - (Module.finrank ℝ E : ℝ))/(2*(t-s)) := by
  let : SecondCountableTopology M := compactSecondCountable (I := I)
  let f : ℝ → M → ℝ := fun r z => ∫ y, K z r y s * Real.log (K z r y s) ∂sliceVolume g s
  have hfd := DifferentialGeometry.Analysis.hasDerivAt_integral_of_contMDiffOn
    (sliceVolume g s) isOpen_Ioo _ (kernel_entropy_time_smooth hK has x) ⟨hst,htb⟩
  have hfs : ContMDiff I 𝓘(ℝ,ℝ) ∞ (f t) := by
    simpa only [one_smul] using
      (kernel_entropy_spatial_smooth hK has hst htb).integral_smul_continuous
        (sliceVolume g s) _ (fun _ => (1 : ℝ)) continuous_const
  have hlog : HasDerivAt (fun r => Real.log (4*Real.pi*(r-s))) (1/(t-s)) t := by
    have hd := ((hasDerivAt_id t).sub_const s).const_mul (4*Real.pi)
    have hh := hd.log (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
      (sub_pos.mpr hst).ne')
    convert hh using 1
    · rfl
    · dsimp only [id]
      field_simp
  have hn := ((hfd.neg.sub (hlog.const_mul ((Module.finrank ℝ E : ℝ)/2))).sub_const
    ((Module.finrank ℝ E : ℝ)/2))
  have hlap : laplacian (LeviCivita (g t)) (g t) (pointedNashEntropy g K s t) x =
      -laplacian (LeviCivita (g t)) (g t) (f t) x := by
    unfold pointedNashEntropy
    rw [laplacian_sub_const _ _ _
      ((hfs.neg.sub_const _).mdifferentiable (by simp)) x]
    rw [laplacian_sub_const _ _ _ (hfs.neg.mdifferentiable (by simp)) x]
    have hh := laplacian_const_smul (LeviCivita (g t)) (g t) (-1)
      (hfs.mdifferentiable (by simp))
      ((gradientFun_smooth (g t) hfs).mdifferentiable (by simp) x)
    have he : (-1 : ℝ) • f t = (fun z => -f t z) := by
      funext z
      simp only [Pi.smul_apply,smul_eq_mul,neg_one_mul]
    rw [he] at hh
    simpa only [neg_one_mul] using hh
  change HasDerivAt (fun r => pointedNashEntropy g K s r x) _ t at hn
  rw [hn.deriv,hlap,kernelFisherTrace_eq_integral]
  have hres := kernel_entropy_residual hK has hst htb x
  change deriv (fun r => f r x) t - laplacian (LeviCivita (g t)) (g t) (f t) x = _ at hres
  rw [hfd.deriv] at hres
  dsimp only [f] at hres
  have hgap : t-s ≠ 0 := (sub_pos.mpr hst).ne'
  field_simp
  nlinarith
end RicciFlow.Bamler.Entropy
