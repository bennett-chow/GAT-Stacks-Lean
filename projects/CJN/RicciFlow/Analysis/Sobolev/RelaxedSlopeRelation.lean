/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.AsymptoticSlopeL2
import RicciFlow.Analysis.Sobolev.CheegerEnergyConvexity
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.MeasureTheory.Function.LpOrder

/-!
# Actual relaxed slope relations

Start with actual bounded Lipschitz L2 representatives and their almost-everywhere
L2 slope majorants, then take the strong closure of these pairs. The resulting
relation is closed and convex, has nonnegative slope components, and bounds the
actual Cheeger energy. Membership has actual Lipschitz approximation witnesses.
Pointwise minimality and locality are not assumed in this definition.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace MeasureTheory
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Actual Lipschitz function classes paired with almost-everywhere L2 slope majorants. -/
def boundedLipschitzSlopePairs (μ : Measure X) : Set (Lp ℝ 2 μ × Lp ℝ 2 μ) :=
  {p | ∃ (f : X →ᵇ ℝ) (K : ℝ≥0) (_ : LipschitzWith K f) (hf : MemLp f 2 μ),
    hf.toLp f = p.1 ∧ ∀ᵐ x ∂μ, (asymptoticLipschitz f x).toReal ≤ p.2 x}

/-- Strong L2 closure of the actual Lipschitz slope-majorant pairs. -/
def IsRelaxedSlope (μ : Measure X) (u G : Lp ℝ 2 μ) : Prop :=
  (u, G) ∈ closure (boundedLipschitzSlopePairs μ)

theorem convex_boundedLipschitzSlopePairs (μ : Measure X) :
    Convex ℝ (boundedLipschitzSlopePairs μ) := by
  intro p hp q hq a b ha hb _hab
  obtain ⟨f, K, hK, hf, hfu, hG⟩ := hp
  obtain ⟨g, L, hL, hg, hgv, hH⟩ := hq
  let w : X →ᵇ ℝ := a • f + b • g
  have hw : MemLp w 2 μ := (hf.const_smul a).add (hg.const_smul b)
  refine ⟨w, ‖a‖₊ * K + ‖b‖₊ * L,
    ((lipschitzWith_smul a).comp hK).add ((lipschitzWith_smul b).comp hL), hw, ?_, ?_⟩
  · change hw.toLp w = a • p.1 + b • q.1
    exact (MemLp.toLp_add (hf.const_smul a) (hg.const_smul b)).trans
      (by rw [MemLp.toLp_const_smul a hf, MemLp.toLp_const_smul b hg, hfu, hgv])
  · filter_upwards [hG, hH, Lp.coeFn_add (a • p.2) (b • q.2),
      Lp.coeFn_smul a p.2, Lp.coeFn_smul b q.2] with x hx hy hadd ha' hb'
    change (asymptoticLipschitz w x).toReal ≤ (a • p.2 + b • q.2) x
    rw [hadd, Pi.add_apply, ha', hb', Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    have hscale (c : ℝ) : LipschitzWith ‖c‖₊ (fun y : ℝ => c * y) :=
      lipschitzWith_smul c
    have hs : asymptoticLipschitz w x ≤
        (‖a‖₊ : ℝ≥0∞) * asymptoticLipschitz f x +
          (‖b‖₊ : ℝ≥0∞) * asymptoticLipschitz g x := by
      exact (asymptoticLipschitz_add_le _ _ x).trans
        (add_le_add (asymptoticLipschitz_comp_le (hscale a) f x)
          (asymptoticLipschitz_comp_le (hscale b) g x))
    have hfin : (‖a‖₊ : ℝ≥0∞) * asymptoticLipschitz f x +
        (‖b‖₊ : ℝ≥0∞) * asymptoticLipschitz g x ≠ ∞ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top
        (asymptoticLipschitz_ne_top hK x), ENNReal.mul_ne_top ENNReal.coe_ne_top
          (asymptoticLipschitz_ne_top hL x)⟩
    have ht := ENNReal.toReal_mono hfin hs
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (asymptoticLipschitz_ne_top hK x)) (ENNReal.mul_ne_top ENNReal.coe_ne_top
        (asymptoticLipschitz_ne_top hL x))] at ht
    simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnnorm,
      Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at ht
    exact ht.trans (add_le_add (mul_le_mul_of_nonneg_left hx ha)
      (mul_le_mul_of_nonneg_left hy hb))

theorem isClosed_relaxedSlopePairs (μ : Measure X) :
    IsClosed {p : Lp ℝ 2 μ × Lp ℝ 2 μ | IsRelaxedSlope μ p.1 p.2} :=
  isClosed_closure

theorem convex_relaxedSlopePairs (μ : Measure X) :
    Convex ℝ {p : Lp ℝ 2 μ × Lp ℝ 2 μ | IsRelaxedSlope μ p.1 p.2} :=
  (convex_boundedLipschitzSlopePairs μ).closure

theorem IsRelaxedSlope.nonneg {μ : Measure X} {u G : Lp ℝ 2 μ}
    (h : IsRelaxedSlope μ u G) : 0 ≤ G := by
  have hs : closure (boundedLipschitzSlopePairs μ) ⊆
      {p : Lp ℝ 2 μ × Lp ℝ 2 μ | 0 ≤ p.2} := by
    apply closure_minimal _ (isClosed_le continuous_const continuous_snd)
    rintro p ⟨f, K, _hK, _hf, _he, hG⟩
    apply (Lp.coeFn_nonneg p.2).mp
    filter_upwards [hG] with x hx
    exact ENNReal.toReal_nonneg.trans hx
  exact hs h

theorem IsRelaxedSlope.cheegerEnergy_le {μ : Measure X} {u G : Lp ℝ 2 μ}
    (h : IsRelaxedSlope μ u G) :
    cheegerEnergy μ u ≤ (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (‖G‖ ^ 2) := by
  let E : Set (Lp ℝ 2 μ × Lp ℝ 2 μ) :=
    {p | cheegerEnergy μ p.1 ≤ (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (‖p.2‖ ^ 2)}
  have hE : IsClosed E := by
    have hc : Continuous (fun p : Lp ℝ 2 μ × Lp ℝ 2 μ =>
        (p.1, (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (‖p.2‖ ^ 2))) :=
      continuous_fst.prodMk ((ENNReal.continuous_const_mul (by norm_num)).comp
        (ENNReal.continuous_ofReal.comp (continuous_snd.norm.pow 2)))
    exact (lowerSemicontinuous_cheegerEnergy μ).isClosed_epigraph.preimage hc
  apply closure_minimal (s := boundedLipschitzSlopePairs μ) (t := E) ?_ hE h
  rintro p ⟨f, K, hK, hf, hfu, hG⟩
  change cheegerEnergy μ p.1 ≤ _
  rw [← hfu]
  exact (cheegerEnergy_le_lipschitzPreEnergy f hK hf).trans
    (lipschitzPreEnergy_le_half_norm_sq_of_slope_le hK p.2 hG)

theorem isClosed_relaxedSlopes (μ : Measure X) (u : Lp ℝ 2 μ) :
    IsClosed {G | IsRelaxedSlope μ u G} :=
  (isClosed_relaxedSlopePairs μ).preimage (continuous_const.prodMk continuous_id)

theorem convex_relaxedSlopes (μ : Measure X) (u : Lp ℝ 2 μ) :
    Convex ℝ {G | IsRelaxedSlope μ u G} := by
  intro G hG H hH a b ha hb hab
  have h := convex_relaxedSlopePairs μ (show (u, G) ∈ _ from hG)
    (show (u, H) ∈ _ from hH) ha hb hab
  change IsRelaxedSlope μ (a • u + b • u) (a • G + b • H) at h
  simpa only [mem_ofPred_eq, ← add_smul, hab, one_smul] using h

theorem IsRelaxedSlope.cheegerEnergy_ne_top {μ : Measure X} {u G : Lp ℝ 2 μ}
    (h : IsRelaxedSlope μ u G) : cheegerEnergy μ u ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) h.cheegerEnergy_le

theorem IsRelaxedSlope.exists_lipschitz_approximation {μ : Measure X} {u G : Lp ℝ 2 μ}
    (h : IsRelaxedSlope μ u G) :
    ∃ (f : ℕ → X →ᵇ ℝ) (K : ℕ → ℝ≥0) (_ : ∀ n, LipschitzWith (K n) (f n))
      (hf : ∀ n, MemLp (f n) 2 μ) (g : ℕ → Lp ℝ 2 μ),
      (∀ n, ∀ᵐ x ∂μ, (asymptoticLipschitz (f n) x).toReal ≤ g n x) ∧
      Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 u) ∧ Tendsto g atTop (𝓝 G) := by
  obtain ⟨p, hp, hlim⟩ := mem_closure_iff_seq_limit.mp h
  choose f K hK hf he hG using hp
  refine ⟨f, K, hK, hf, fun n => (p n).2, hG, ?_, (continuous_snd.tendsto (u, G)).comp hlim⟩
  simpa only [Function.comp_def, he] using (continuous_fst.tendsto (u, G)).comp hlim

end MeasureTheory
