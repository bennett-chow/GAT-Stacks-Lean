/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.RelaxedSlopeCalculus
import RicciFlow.Topology.MetricSpace.PointwiseSlopeProduct
import RicciFlow.MeasureTheory.Function.MeasurableL2Multiplier

/-!
# Bounded Lipschitz localization of actual relaxed slopes

Multiplication by a bounded Lipschitz function preserves finite Cheeger energy.
The actual relaxed-slope majorant retains the spatially varying asymptotic slope
of the multiplier. The finite-energy input need not be bounded, and the
multiplier need not be in L2; in particular finite total measure is not assumed.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace MeasureTheory
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

theorem IsRelaxedSlope.exists_lipschitz_mul {μ : Measure X} {u G : Lp ℝ 2 μ}
    (hG : IsRelaxedSlope μ u G) (ψ : X →ᵇ ℝ) {K : ℝ≥0} (hψ : LipschitzWith K ψ) :
    ∃ w R : Lp ℝ 2 μ, IsRelaxedSlope μ w R ∧
      (∀ᵐ x ∂μ, w x = ψ x * u x) ∧
      ∀ᵐ x ∂μ, R x = |ψ x| * G x + (asymptoticLipschitz ψ x).toReal * |u x| := by
  obtain ⟨f, L, hL, hf, v, hslope, hflim, hvlim⟩ := hG.exists_lipschitz_approximation
  have ha : MemLp ψ ∞ μ := memLp_top_of_bound ψ.continuous.aestronglyMeasurable
    ‖ψ‖ (Eventually.of_forall ψ.norm_coe_le_norm)
  have hb : MemLp (fun x => |ψ x|) ∞ μ := memLp_top_of_bound
    ψ.continuous.abs.aestronglyMeasurable ‖ψ‖
      (Eventually.of_forall fun x => by
        simpa only [Real.norm_eq_abs, abs_abs] using ψ.norm_coe_le_norm x)
  have hc : MemLp (fun x => (asymptoticLipschitz ψ x).toReal) ∞ μ :=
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
  refine ⟨w, R, ?_, ?_, ?_⟩
  · apply (isClosed_relaxedSlopePairs μ).mem_of_tendsto (hwlim.prodMk_nhds hRlim)
    apply Eventually.of_forall
    intro n
    apply subset_closure
    have hprod : MemLp (ψ * f n) 2 μ := ha.mul (hf n)
    refine ⟨ψ * f n, _, BoundedContinuousFunction.lipschitzWith_mul_real hψ (hL n),
      hprod, ?_, ?_⟩
    · apply Lp.ext
      filter_upwards [hprod.coeFn_toLp, ha.coeFn_toLp, (hf n).coeFn_toLp,
        Lp.coeFn_mulL2 a ((hf n).toLp (f n))] with x hx hy hz ht
      dsimp only [Function.comp_def]
      rw [ht, show a x = ψ x from hy, hz]
      exact hx
    · filter_upwards [hslope n, hb.coeFn_toLp, hc.coeFn_toLp, (hf n).coeFn_toLp,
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
      dsimp only [Function.comp_def]
      rw [hadd, Pi.add_apply, hm1, hm2, show b x = |ψ x| from hb',
        show c x = (asymptoticLipschitz ψ x).toReal from hc', habs, hf']
      exact ht.trans (add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
        (le_of_eq (mul_comm _ _)))
  · filter_upwards [Lp.coeFn_mulL2 a u, ha.coeFn_toLp] with x hx hy
    exact hx.trans (by rw [show a x = ψ x from hy])
  · filter_upwards [Lp.coeFn_add (Lp.mulL2 b G) (Lp.mulL2 c |u|),
      Lp.coeFn_mulL2 b G, Lp.coeFn_mulL2 c |u|, Lp.coeFn_abs u,
      hb.coeFn_toLp, hc.coeFn_toLp] with x hx hy hz ha' hb' hc'
    simpa only [R, Pi.add_apply, hy, hz, ha', show b x = |ψ x| from hb',
      show c x = (asymptoticLipschitz ψ x).toReal from hc'] using hx


theorem cheegerEnergy_lipschitz_mul_ne_top {μ : Measure X} (u w : Lp ℝ 2 μ)
    (hu : cheegerEnergy μ u ≠ ∞) (ψ : X →ᵇ ℝ) {K : ℝ≥0} (hψ : LipschitzWith K ψ)
    (hw : ∀ᵐ x ∂μ, w x = ψ x * u x) : cheegerEnergy μ w ≠ ∞ := by
  obtain ⟨w', R, hR, hw', _⟩ := (minimalRelaxedSlope_spec u hu).1.exists_lipschitz_mul ψ hψ
  have he : w = w' := by
    apply Lp.ext
    filter_upwards [hw, hw'] with x hx hy
    exact hx.trans hy.symm
  simpa only [he] using hR.cheegerEnergy_ne_top

end MeasureTheory

namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [ProperSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X]

theorem minimalRelaxedSlope_lipschitz_mul_le {μ : Measure X} (u w : Lp ℝ 2 μ)
    (hu : cheegerEnergy μ u ≠ ∞) (ψ : X →ᵇ ℝ) {K : ℝ≥0} (hψ : LipschitzWith K ψ)
    (hw : ∀ᵐ x ∂μ, w x = ψ x * u x) :
    ∀ᵐ x ∂μ, minimalRelaxedSlope w (cheegerEnergy_lipschitz_mul_ne_top u w hu ψ hψ hw) x ≤
      |ψ x| * minimalRelaxedSlope u hu x + (asymptoticLipschitz ψ x).toReal * |u x| := by
  obtain ⟨w', R, hR, hw', hrepr⟩ := (minimalRelaxedSlope_spec u hu).1.exists_lipschitz_mul ψ hψ
  have he : w' = w := by
    apply Lp.ext
    filter_upwards [hw', hw] with x hx hy
    exact hx.trans hy.symm
  rw [he] at hR
  have hle := minimalRelaxedSlope_le w (cheegerEnergy_lipschitz_mul_ne_top u w hu ψ hψ hw) hR
  filter_upwards [(Lp.coeFn_le _ _).mpr hle, hrepr] with x hx hy
  exact hx.trans_eq hy

end MeasureTheory
