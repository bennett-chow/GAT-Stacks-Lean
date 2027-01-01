/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.BoundedRelaxedSlopeRecovery
import RicciFlow.Topology.MetricSpace.PointwiseSlopeProduct
import RicciFlow.MeasureTheory.Function.MeasurableL2Multiplier

/-!
# Bounded finite-energy Leibniz calculus

Actual clipped recovery sequences and strong bounded measurable multiplication
construct the pointwise Leibniz relaxed slope. Both factors are essentially
bounded finite-energy L2 classes. No finite total measure is required.
Pointwise minimality on proper spaces gives the canonical Leibniz inequality.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace MeasureTheory
variable {X : Type*} [MeasurableSpace X]

private theorem bounded_multiplier_lift {μ : Measure X} (f : ℕ → X → ℝ) (u : X → ℝ)
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hu : AEStronglyMeasurable u μ)
    {C : ℝ≥0} (hC : ∀ n, ∀ᵐ x ∂μ, |f n x| ≤ C) (hCu : ∀ᵐ x ∂μ, |u x| ≤ C)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (u x))) :
    ∃ (a : ℕ → Lp ℝ ∞ μ) (b : Lp ℝ ∞ μ),
      (∀ n, (a n : X → ℝ) =ᵐ[μ] f n) ∧ (b : X → ℝ) =ᵐ[μ] u ∧
      (∀ n, ∀ᵐ x ∂μ, |a n x| ≤ C) ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => a n x) atTop (𝓝 (b x)) := by
  have hfm (n : ℕ) : MemLp (f n) ∞ μ :=
    memLp_top_of_bound (hf n) C (by simpa only [Real.norm_eq_abs] using hC n)
  have hum : MemLp u ∞ μ :=
    memLp_top_of_bound hu C (by simpa only [Real.norm_eq_abs] using hCu)
  refine ⟨fun n => (hfm n).toLp (f n), hum.toLp u,
    fun n => (hfm n).coeFn_toLp, hum.coeFn_toLp, ?_, ?_⟩
  · intro n
    filter_upwards [(hfm n).coeFn_toLp, hC n] with x hx hy
    rwa [hx]
  · filter_upwards [hlim, countable_iInter_mem.mpr (fun n => (hfm n).coeFn_toLp),
      hum.coeFn_toLp] with x hx he hb
    have he' (n : ℕ) : (hfm n).toLp (f n) x = f n x := mem_iInter.mp he n
    simpa only [he', hb] using hx

variable [PseudoMetricSpace X]

theorem IsRelaxedSlope.exists_bounded_product {μ : Measure X} {u v G H : Lp ℝ 2 μ}
    (hG : IsRelaxedSlope μ u G) (hH : IsRelaxedSlope μ v H)
    {C D : ℝ≥0} (hC : ∀ᵐ x ∂μ, |u x| ≤ C) (hD : ∀ᵐ x ∂μ, |v x| ≤ D) :
    ∃ w R : Lp ℝ 2 μ, IsRelaxedSlope μ w R ∧
      (∀ᵐ x ∂μ, w x = u x * v x) ∧
      ∀ᵐ x ∂μ, R x = |u x| * H x + |v x| * G x := by
  obtain ⟨f, K, hK, hf, Gn, hfC, hfs, hflim, hGlim⟩ :=
    hG.exists_bounded_lipschitz_approximation hC
  obtain ⟨g, L, hL, hg, Hn, hgD, hgs, hglim, hHlim⟩ :=
    hH.exists_bounded_lipschitz_approximation hD
  obtain ⟨φ, hφ, hfpoint⟩ := (tendstoInMeasure_of_tendsto_Lp hflim).exists_seq_tendsto_ae
  obtain ⟨ψ, hψ, hgpoint⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hglim.comp hφ.tendsto_atTop)).exists_seq_tendsto_ae
  let ι := φ ∘ ψ
  have hι : Tendsto ι atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have hfpoint' : ∀ᵐ x ∂μ, Tendsto (fun n => f (ι n) x) atTop (𝓝 (u x)) := by
    filter_upwards [hfpoint, countable_iInter_mem.mpr (fun n => (hf (ι n)).coeFn_toLp)]
      with x hx he
    exact (hx.comp hψ.tendsto_atTop).congr'
      (Eventually.of_forall fun n => mem_iInter.mp he n)
  have hgpoint' : ∀ᵐ x ∂μ, Tendsto (fun n => g (ι n) x) atTop (𝓝 (v x)) := by
    filter_upwards [hgpoint, countable_iInter_mem.mpr (fun n => (hg (ι n)).coeFn_toLp)]
      with x hx he
    exact hx.congr' (Eventually.of_forall fun n => mem_iInter.mp he n)
  obtain ⟨a, b, hae, hbe, haC, halim⟩ := bounded_multiplier_lift
    (fun n x => f (ι n) x) u (fun n => (hf (ι n)).aestronglyMeasurable)
    (Lp.aestronglyMeasurable u) (fun n => Eventually.of_forall (hfC (ι n))) hC hfpoint'
  obtain ⟨A, B, hAe, hBe, hAC, hAlim⟩ := bounded_multiplier_lift
    (fun n x => |f (ι n) x|) (fun x => |u x|)
    (fun n => (continuous_abs.comp_aestronglyMeasurable (hf (ι n)).aestronglyMeasurable))
    (continuous_abs.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))
    (fun n => Eventually.of_forall fun x => by simpa only [abs_abs] using hfC (ι n) x)
    (by simpa only [abs_abs] using hC) (hfpoint'.mono fun x hx => hx.abs)
  obtain ⟨J, Q, hJe, hQe, hJD, hJlim⟩ := bounded_multiplier_lift
    (fun n x => |g (ι n) x|) (fun x => |v x|)
    (fun n => (continuous_abs.comp_aestronglyMeasurable (hg (ι n)).aestronglyMeasurable))
    (continuous_abs.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v))
    (fun n => Eventually.of_forall fun x => by simpa only [abs_abs] using hgD (ι n) x)
    (by simpa only [abs_abs] using hD) (hgpoint'.mono fun x hx => hx.abs)
  let w := Lp.mulL2 b v
  let R := Lp.mulL2 B H + Lp.mulL2 Q G
  have hwlim := Lp.tendsto_mulL2_of_ae_tendsto a b haC halim (hglim.comp hι)
  have hRlim := (Lp.tendsto_mulL2_of_ae_tendsto A B hAC hAlim (hHlim.comp hι)).add
    (Lp.tendsto_mulL2_of_ae_tendsto J Q hJD hJlim (hGlim.comp hι))
  refine ⟨w, R, ?_, ?_, ?_⟩
  · apply (isClosed_relaxedSlopePairs μ).mem_of_tendsto (hwlim.prodMk_nhds hRlim)
    apply Eventually.of_forall
    intro n
    apply subset_closure
    have hprod : MemLp (f (ι n) * g (ι n)) 2 μ := by
      have hfTop : MemLp (f (ι n)) ∞ μ :=
        memLp_top_of_bound (hf (ι n)).aestronglyMeasurable C
          (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hfC (ι n) x)
      exact hfTop.mul (hg (ι n))
    refine ⟨f (ι n) * g (ι n), _,
      BoundedContinuousFunction.lipschitzWith_mul_real (hK (ι n)) (hL (ι n)), hprod, ?_, ?_⟩
    · apply Lp.ext
      filter_upwards [hprod.coeFn_toLp, Lp.coeFn_mulL2 (a n) ((hg (ι n)).toLp (g (ι n))),
        hae n, (hg (ι n)).coeFn_toLp] with x hx hy hz ht
      dsimp only [Function.comp_def]
      rw [hy, hz, ht]
      exact hx
    · filter_upwards [hfs (ι n), hgs (ι n), hAe n, hJe n,
        Lp.coeFn_add (Lp.mulL2 (A n) (Hn (ι n))) (Lp.mulL2 (J n) (Gn (ι n))),
        Lp.coeFn_mulL2 (A n) (Hn (ι n)), Lp.coeFn_mulL2 (J n) (Gn (ι n))]
        with x hfx hgx hAx hJx hadd hmul1 hmul2
      have hbound := asymptoticLipschitz_mul_le (hK (ι n)) (hL (ι n)) x
      have hfin1 := ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := ‖f (ι n) x‖₊))
        (asymptoticLipschitz_ne_top (hL (ι n)) x)
      have hfin2 := ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := ‖g (ι n) x‖₊))
        (asymptoticLipschitz_ne_top (hK (ι n)) x)
      have hbnd := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) hbound
      rw [ENNReal.toReal_add hfin1 hfin2] at hbnd
      simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnnorm, Real.norm_eq_abs] at hbnd
      change (asymptoticLipschitz (fun y => f (ι n) y * g (ι n) y) x).toReal ≤ _
      dsimp only [Function.comp_def]
      rw [hadd, Pi.add_apply, hmul1, hmul2, hAx, hJx]
      exact hbnd.trans (add_le_add (mul_le_mul_of_nonneg_left hgx (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hfx (abs_nonneg _)))
  · filter_upwards [Lp.coeFn_mulL2 b v, hbe] with x hx hy
    exact hx.trans (by rw [hy])
  · filter_upwards [Lp.coeFn_add (Lp.mulL2 B H) (Lp.mulL2 Q G),
      Lp.coeFn_mulL2 B H, Lp.coeFn_mulL2 Q G, hBe, hQe] with x hx hy hz ht hs
    simpa only [R, Pi.add_apply, hy, hz, ht, hs] using hx


variable [OpensMeasurableSpace X]

theorem cheegerEnergy_bounded_product_ne_top {μ : Measure X} (u v w : Lp ℝ 2 μ)
    (hu : cheegerEnergy μ u ≠ ∞) (hv : cheegerEnergy μ v ≠ ∞)
    {C D : ℝ≥0} (hC : ∀ᵐ x ∂μ, |u x| ≤ C) (hD : ∀ᵐ x ∂μ, |v x| ≤ D)
    (hw : ∀ᵐ x ∂μ, w x = u x * v x) : cheegerEnergy μ w ≠ ∞ := by
  obtain ⟨w', R, hR, hw', _⟩ :=
    (minimalRelaxedSlope_spec u hu).1.exists_bounded_product
      (minimalRelaxedSlope_spec v hv).1 hC hD
  have he : w = w' := by
    apply Lp.ext
    filter_upwards [hw, hw'] with x hx hy
    exact hx.trans hy.symm
  simpa only [he] using hR.cheegerEnergy_ne_top

end MeasureTheory

namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [ProperSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X]

theorem minimalRelaxedSlope_bounded_product_le {μ : Measure X} (u v w : Lp ℝ 2 μ)
    (hu : cheegerEnergy μ u ≠ ∞) (hv : cheegerEnergy μ v ≠ ∞)
    {C D : ℝ≥0} (hC : ∀ᵐ x ∂μ, |u x| ≤ C) (hD : ∀ᵐ x ∂μ, |v x| ≤ D)
    (hw : ∀ᵐ x ∂μ, w x = u x * v x) :
    ∀ᵐ x ∂μ, minimalRelaxedSlope w
      (cheegerEnergy_bounded_product_ne_top u v w hu hv hC hD hw) x ≤
      |u x| * minimalRelaxedSlope v hv x + |v x| * minimalRelaxedSlope u hu x := by
  obtain ⟨w', R, hR, hw', hrepr⟩ :=
    (minimalRelaxedSlope_spec u hu).1.exists_bounded_product
      (minimalRelaxedSlope_spec v hv).1 hC hD
  have he : w' = w := by
    apply Lp.ext
    filter_upwards [hw', hw] with x hx hy
    exact hx.trans hy.symm
  rw [he] at hR
  have hle := minimalRelaxedSlope_le w
    (cheegerEnergy_bounded_product_ne_top u v w hu hv hC hD hw) hR
  filter_upwards [(Lp.coeFn_le _ _).mpr hle, hrepr] with x hx hy
  exact hx.trans_eq hy

end MeasureTheory
