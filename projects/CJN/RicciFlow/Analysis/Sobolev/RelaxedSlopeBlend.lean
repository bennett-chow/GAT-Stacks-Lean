/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Topology.MetricSpace.PointwiseSlopeMultiplier
import RicciFlow.Analysis.Sobolev.RelaxedSlopeRelation

/-!
# Spatial blending of actual relaxed slopes

Two relaxed slopes of the same L2 class can be blended by an actual bounded
Lipschitz cutoff taking values in [0,1]. The proof blends the original
Lipschitz pairs, retaining the cutoff error proportional to their function
difference, and passes to the strong product closure. No finite volume or
pointwise minimality is assumed.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace MeasureTheory
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]

private theorem mulL2_one_sub_add (χ : X →ᵇ ℝ) (μ : Measure X) (u : Lp ℝ 2 μ) :
    χ.mulL2 μ u + (1 - χ).mulL2 μ u = u := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (χ.mulL2 μ u) ((1 - χ).mulL2 μ u),
    χ.coeFn_mulL2 μ u, (1 - χ).coeFn_mulL2 μ u] with x ha hb hc
  simp only [ha, Pi.add_apply, hb, hc, BoundedContinuousFunction.coe_sub,
    Pi.sub_apply, BoundedContinuousFunction.coe_one, Pi.one_apply]
  ring

private theorem boundedLipschitzSlopePairs_blend
    {μ : Measure X} (χ : X →ᵇ ℝ) {L : ℝ≥0} (hχ : LipschitzWith L χ)
    (h01 : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    {p q : Lp ℝ 2 μ × Lp ℝ 2 μ}
    (hp : p ∈ boundedLipschitzSlopePairs μ) (hq : q ∈ boundedLipschitzSlopePairs μ) :
    (χ.mulL2 μ p.1 + (1 - χ).mulL2 μ q.1,
      χ.mulL2 μ p.2 + (1 - χ).mulL2 μ q.2 + (L : ℝ) • |p.1 - q.1|) ∈
        boundedLipschitzSlopePairs μ := by
  obtain ⟨f, K, hf, hf2, he, hF⟩ := hp
  obtain ⟨g, J, hg, hg2, hq', hG⟩ := hq
  let w : X →ᵇ ℝ := χ * f + (1 - χ) * g
  have hχ' : LipschitzWith L (1 - χ : X →ᵇ ℝ) := by
    change LipschitzWith L (fun x => 1 - χ x)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have he : (1 - χ x) - (1 - χ y) = -(χ x - χ y) := by ring
    simpa only [Real.dist_eq, he, abs_neg] using hχ.dist_le_mul x y
  have hw : LipschitzWith (‖χ‖₊ * K + ‖f‖₊ * L + (‖1 - χ‖₊ * J + ‖g‖₊ * L)) w :=
    (BoundedContinuousFunction.lipschitzWith_mul_real hχ hf).add
      (BoundedContinuousFunction.lipschitzWith_mul_real hχ' hg)
  have hw2 : MemLp w 2 μ := ((χ.memLp_top).mul (r := 2) hf2).add
    (((1 - χ).memLp_top).mul (r := 2) hg2)
  refine ⟨w, _, hw, hw2, ?_, ?_⟩
  · change hw2.toLp w = _
    rw [← he, ← hq', χ.mulL2_toLp hf2, (1 - χ).mulL2_toLp hg2]
    exact MemLp.toLp_add _ _
  · filter_upwards [hF, hG, hf2.coeFn_toLp, hg2.coeFn_toLp,
      Lp.coeFn_add (χ.mulL2 μ p.2 + (1 - χ).mulL2 μ q.2) ((L : ℝ) • |p.1 - q.1|),
      Lp.coeFn_add (χ.mulL2 μ p.2) ((1 - χ).mulL2 μ q.2),
      χ.coeFn_mulL2 μ p.2, (1 - χ).coeFn_mulL2 μ q.2,
      Lp.coeFn_smul (L : ℝ) |p.1 - q.1|, Lp.coeFn_abs (p.1 - q.1),
      Lp.coeFn_sub p.1 q.1] with x hFx hGx hfx hgx hadd hadd' hχx hχx' hsm hab hsub
    have hs := asymptoticLipschitz_blend_le hχ hf hg x (h01 x)
    have hfin : ENNReal.ofReal (χ x) * asymptoticLipschitz f x +
        ENNReal.ofReal (1 - χ x) * asymptoticLipschitz g x +
        (‖f x - g x‖₊ : ℝ≥0∞) * L ≠ ∞ := by
      exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (asymptoticLipschitz_ne_top hf x),
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top (asymptoticLipschitz_ne_top hg x)⟩,
        ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top⟩
    have ht := ENNReal.toReal_mono hfin hs
    have hfinf : ENNReal.ofReal (χ x) * asymptoticLipschitz f x ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (asymptoticLipschitz_ne_top hf x)
    have hfing : ENNReal.ofReal (1 - χ x) * asymptoticLipschitz g x ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (asymptoticLipschitz_ne_top hg x)
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hfinf, hfing⟩)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top),
      ENNReal.toReal_add hfinf hfing] at ht
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (h01 x).1,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (h01 x).2), ENNReal.coe_toReal,
      coe_nnnorm, Real.norm_eq_abs] at ht
    change (asymptoticLipschitz w x).toReal ≤ _
    simp only [hadd, Pi.add_apply, hadd', hχx, hχx', hsm, Pi.smul_apply,
      smul_eq_mul, hab, hsub, Pi.sub_apply, BoundedContinuousFunction.coe_sub,
      BoundedContinuousFunction.coe_one, Pi.one_apply]
    rw [he] at hfx
    rw [hq'] at hgx
    rw [hfx, hgx]
    exact ht.trans (by
      have hh := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hFx (h01 x).1)
        (mul_le_mul_of_nonneg_left hGx (sub_nonneg.mpr (h01 x).2)))
        (le_refl (|f x - g x| * (L : ℝ)))
      simpa only [mul_comm (L : ℝ)] using hh)

/-- Spatial convex blending preserves the relaxed-slope relation at a fixed function. -/
theorem IsRelaxedSlope.blend {μ : Measure X} {u G H : Lp ℝ 2 μ}
    (hG : IsRelaxedSlope μ u G) (hH : IsRelaxedSlope μ u H)
    (χ : X →ᵇ ℝ) {L : ℝ≥0} (hχ : LipschitzWith L χ)
    (h01 : ∀ x, χ x ∈ Icc (0 : ℝ) 1) :
    IsRelaxedSlope μ u (χ.mulL2 μ G + (1 - χ).mulL2 μ H) := by
  let T (p : (Lp ℝ 2 μ × Lp ℝ 2 μ) × (Lp ℝ 2 μ × Lp ℝ 2 μ)) :=
    (χ.mulL2 μ p.1.1 + (1 - χ).mulL2 μ p.2.1,
      χ.mulL2 μ p.1.2 + (1 - χ).mulL2 μ p.2.2 + (L : ℝ) • |p.1.1 - p.2.1|)
  have hT : Continuous T := by
    dsimp only [T]
    have ha := (χ.mulL2 μ).continuous
    have hb := ((1 - χ).mulL2 μ).continuous
    have hd : Continuous (fun p : (Lp ℝ 2 μ × Lp ℝ 2 μ) ×
        (Lp ℝ 2 μ × Lp ℝ 2 μ) => |p.1.1 - p.2.1|) :=
      ((continuous_fst.fst).sub (continuous_snd.fst)).sup
        (((continuous_fst.fst).sub (continuous_snd.fst)).neg)
    have he : Continuous (fun p : (Lp ℝ 2 μ × Lp ℝ 2 μ) ×
        (Lp ℝ 2 μ × Lp ℝ 2 μ) => (L : ℝ) • |p.1.1 - p.2.1|) :=
      (continuous_const (y := (L : ℝ))).smul hd
    exact ((ha.comp (continuous_fst.fst)).add (hb.comp (continuous_snd.fst))).prodMk
      (((ha.comp (continuous_fst.snd)).add (hb.comp (continuous_snd.snd))).add
        he)
  have hclosed : IsClosed {p | IsRelaxedSlope μ (T p).1 (T p).2} :=
    (isClosed_relaxedSlopePairs μ).preimage hT
  have hmem : ((u, G), (u, H)) ∈ closure
      ((boundedLipschitzSlopePairs μ) ×ˢ (boundedLipschitzSlopePairs μ)) := by
    rw [closure_prod_eq]
    exact ⟨hG, hH⟩
  have hout := closure_minimal (s := (boundedLipschitzSlopePairs μ) ×ˢ
      (boundedLipschitzSlopePairs μ)) (t := {p | IsRelaxedSlope μ (T p).1 (T p).2})
    (by
      intro p hp
      exact subset_closure (boundedLipschitzSlopePairs_blend χ hχ h01 hp.1 hp.2))
    hclosed hmem
  simpa only [mem_ofPred_eq, T, mulL2_one_sub_add, sub_self, abs_zero,
    smul_zero, add_zero] using hout

end MeasureTheory
