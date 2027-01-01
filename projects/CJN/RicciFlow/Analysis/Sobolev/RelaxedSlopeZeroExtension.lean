/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.RelaxedSlopeLipschitzMultiplier
import DifferentialGeometry.Analysis.Integration.Lp.ZeroExtension

/-!
# Supported localization and actual zero extension

A bounded Lipschitz multiplier whose topological support lies inside the
observation set turns a restricted relaxed slope into an actual global relaxed
slope after zero extension. Actual supported Lipschitz recovery and the sharp
spatially varying product majorant prove the claim. This is not arbitrary
zero extension across a boundary.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace MeasureTheory
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
private theorem asymptoticLipschitz_eq_zero_off_tsupport
    {f : X → ℝ} {x : X} (hx : x ∉ tsupport f) : asymptoticLipschitz f x = 0 := by
  have he : f =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  rw [asymptoticLipschitz_congr he, asymptoticLipschitz_const]

omit [OpensMeasurableSpace X] in
theorem isRelaxedSlope_zeroExtend_of_lipschitz {μ : Measure X} {s : Set X}
    (hs : MeasurableSet s) (f : X →ᵇ ℝ) {K : ℝ≥0} (hK : LipschitzWith K f)
    (hf : MemLp f 2 (μ.restrict s)) (hsupp : tsupport (f : X → ℝ) ⊆ s)
    {G : Lp ℝ 2 (μ.restrict s)}
    (hG : ∀ᵐ x ∂μ.restrict s, (asymptoticLipschitz f x).toReal ≤ G x) :
    IsRelaxedSlope μ (Lp.zeroExtend hs (hf.toLp f)) (Lp.zeroExtend hs G) := by
  have he : (Lp.zeroExtend hs (hf.toLp f) : X → ℝ) =ᵐ[μ] f := by
    filter_upwards [Lp.coeFn_zeroExtend hs (hf.toLp f),
      (ae_restrict_iff' hs).mp hf.coeFn_toLp] with x hx hy
    rw [hx]
    by_cases hxs : x ∈ s
    · rw [indicator_of_mem hxs, hy hxs]
    · rw [indicator_of_notMem hxs]
      exact (image_eq_zero_of_notMem_tsupport (fun h => hxs (hsupp h))).symm
  have hfm : MemLp f 2 μ := (memLp_congr_ae he).mp (Lp.memLp _)
  have hto : hfm.toLp f = Lp.zeroExtend hs (hf.toLp f) := by
    apply Lp.ext
    exact hfm.coeFn_toLp.trans he.symm
  apply subset_closure
  refine ⟨f, K, hK, hfm, hto, ?_⟩
  filter_upwards [Lp.coeFn_zeroExtend hs G, (ae_restrict_iff' hs).mp hG] with x hx hy
  rw [hx]
  by_cases hxs : x ∈ s
  · rw [indicator_of_mem hxs]
    exact hy hxs
  · rw [indicator_of_notMem hxs,
      asymptoticLipschitz_eq_zero_off_tsupport (fun h => hxs (hsupp h)), ENNReal.toReal_zero]

end MeasureTheory

namespace MeasureTheory
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

theorem IsRelaxedSlope.exists_lipschitz_mul_zeroExtend {μ : Measure X} {s : Set X}
    (hs : MeasurableSet s) {u G : Lp ℝ 2 (μ.restrict s)}
    (hG : IsRelaxedSlope (μ.restrict s) u G) (ψ : X →ᵇ ℝ)
    {K : ℝ≥0} (hψ : LipschitzWith K ψ) (hsupp : tsupport (ψ : X → ℝ) ⊆ s) :
    ∃ w R : Lp ℝ 2 (μ.restrict s),
      IsRelaxedSlope μ (Lp.zeroExtend hs w) (Lp.zeroExtend hs R) ∧
      (∀ᵐ x ∂μ.restrict s, w x = ψ x * u x) ∧
      ∀ᵐ x ∂μ.restrict s,
        R x = |ψ x| * G x + (asymptoticLipschitz ψ x).toReal * |u x| := by
  let ν := μ.restrict s
  obtain ⟨f, L, hL, hf, v, hslope, hflim, hvlim⟩ := hG.exists_lipschitz_approximation
  have ha : MemLp ψ ∞ ν := memLp_top_of_bound ψ.continuous.aestronglyMeasurable
    ‖ψ‖ (Eventually.of_forall ψ.norm_coe_le_norm)
  have hb : MemLp (fun x => |ψ x|) ∞ ν := memLp_top_of_bound
    ψ.continuous.abs.aestronglyMeasurable ‖ψ‖
      (Eventually.of_forall fun x => by
        simpa only [Real.norm_eq_abs, abs_abs] using ψ.norm_coe_le_norm x)
  have hc : MemLp (fun x => (asymptoticLipschitz ψ x).toReal) ∞ ν :=
    memLp_top_of_bound (measurable_asymptoticLipschitz ψ).ennreal_toReal.aestronglyMeasurable K
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        simpa only [ENNReal.coe_toReal] using ENNReal.toReal_mono
          ENNReal.coe_ne_top (asymptoticLipschitz_le hψ x))
  let a := ha.toLp ψ
  let b := hb.toLp (fun x => |ψ x|)
  let c := hc.toLp (fun x => (asymptoticLipschitz ψ x).toReal)
  let w := Lp.mulL2 a u
  let R := Lp.mulL2 b G + Lp.mulL2 c |u|
  have habslim : Tendsto (fun n => |(hf n).toLp (f n)|) atTop (𝓝 |u|) :=
    (continuous_id.sup continuous_neg).tendsto u |>.comp hflim
  have hwlim := ((Lp.mulL2 a).continuous.tendsto u).comp hflim
  have hRlim := (((Lp.mulL2 b).continuous.tendsto G).comp hvlim).add
    (((Lp.mulL2 c).continuous.tendsto |u|).comp habslim)
  let E := (Lp.zeroExtendₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) (μ := μ) hs).toContinuousLinearMap
  refine ⟨w, R, ?_, ?_, ?_⟩
  · apply (isClosed_relaxedSlopePairs μ).mem_of_tendsto
      ((((E.continuous.tendsto w).comp hwlim)).prodMk_nhds
        ((E.continuous.tendsto R).comp hRlim))
    apply Eventually.of_forall
    intro n
    have hprod : MemLp (ψ * f n) 2 ν := ha.mul (hf n)
    have heq : hprod.toLp (ψ * f n) = Lp.mulL2 a ((hf n).toLp (f n)) := by
      apply Lp.ext
      filter_upwards [hprod.coeFn_toLp, ha.coeFn_toLp, (hf n).coeFn_toLp,
        Lp.coeFn_mulL2 a ((hf n).toLp (f n))] with x hx hy hz ht
      rw [ht, show a x = ψ x from hy, hz]
      exact hx
    have hmajor : ∀ᵐ x ∂ν, (asymptoticLipschitz (ψ * f n) x).toReal ≤
        (Lp.mulL2 b (v n) + Lp.mulL2 c |(hf n).toLp (f n)|) x := by
      filter_upwards [hslope n, hb.coeFn_toLp, hc.coeFn_toLp, (hf n).coeFn_toLp,
        Lp.coeFn_abs ((hf n).toLp (f n)),
        Lp.coeFn_mulL2 b (v n), Lp.coeFn_mulL2 c |(hf n).toLp (f n)|,
        Lp.coeFn_add (Lp.mulL2 b (v n)) (Lp.mulL2 c |(hf n).toLp (f n)|)]
        with x hx hb' hc' hf' habs hm1 hm2 hadd
      have hbound := asymptoticLipschitz_mul_le hψ (hL n) x
      have hfin1 := ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := ‖ψ x‖₊))
        (asymptoticLipschitz_ne_top (hL n) x)
      have hfin2 := ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := ‖f n x‖₊))
        (asymptoticLipschitz_ne_top hψ x)
      have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) hbound
      rw [ENNReal.toReal_add hfin1 hfin2] at ht
      simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnnorm, Real.norm_eq_abs] at ht
      rw [hadd, Pi.add_apply, hm1, hm2, show b x = |ψ x| from hb',
        show c x = (asymptoticLipschitz ψ x).toReal from hc', habs, hf']
      exact ht.trans (add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
        (le_of_eq (mul_comm _ _)))
    have hsprod : tsupport ((ψ * f n : X →ᵇ ℝ) : X → ℝ) ⊆ s :=
      tsupport_mul_subset_left.trans hsupp
    have hh := isRelaxedSlope_zeroExtend_of_lipschitz hs (ψ * f n)
      (BoundedContinuousFunction.lipschitzWith_mul_real hψ (hL n)) hprod hsprod hmajor
    change IsRelaxedSlope μ
      (Lp.zeroExtend hs (Lp.mulL2 a ((hf n).toLp (f n))))
      (Lp.zeroExtend hs (Lp.mulL2 b (v n) + Lp.mulL2 c |(hf n).toLp (f n)|))
    simpa only [heq] using hh
  · filter_upwards [Lp.coeFn_mulL2 a u, ha.coeFn_toLp] with x hx hy
    exact hx.trans (by rw [show a x = ψ x from hy])
  · filter_upwards [Lp.coeFn_add (Lp.mulL2 b G) (Lp.mulL2 c |u|),
      Lp.coeFn_mulL2 b G, Lp.coeFn_mulL2 c |u|, Lp.coeFn_abs u,
      hb.coeFn_toLp, hc.coeFn_toLp] with x hx hy hz ha' hb' hc'
    simpa only [R, Pi.add_apply, hy, hz, ha', show b x = |ψ x| from hb',
      show c x = (asymptoticLipschitz ψ x).toReal from hc'] using hx

end MeasureTheory
