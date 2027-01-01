/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923MapKernel
import RicciFlow.Bamler.MetricFlow.Lemma923MapSliceExamples

/-!
# Non-vacuity of Claim 9.23.4(e)–(g)

Examples for `Lemma923MapKernel` (Bamler, *Compactness theory of the space of super Ricci flows*,
Inventiones 2023, proof of Lemma 9.23, Claim 9.23.4(e)–(g)), with the conclusions used, on the
`0`-dimensional realization `pointRealization` of `Lemma923MapRealizationExamples` and its limit
maps (`pointRealization_exists_limitMap`, `Lemma923MapSliceExamples`).

- `pointPair_isHCenter`: in the one-point flow every point is an `H`-center of every point.
- `pointRealization_claim_f`: Claim 9.23.4(f) at a time of `Q` before `t(x_∞) = 0` (such a time
  exists since `Q` is dense in the window).
- `pointRealization_claim_g`: Claim 9.23.4(g) at two distinct times `w₁ < w₂` of `Q` within the
  `δ` of the claim, with all its hypotheses met; its conclusion gives every point of `X^∞_{w₂}` as
  a value of the limit map at `w₂`.
- `onePoint_isHConcentrated_mono`: `MetricFlow.IsHConcentrated.mono` on the one-point flow.

In dimension `0` all distances vanish, so these examples show that the hypotheses of the claims are
jointly satisfiable; they do not exercise the chart geometry.
-/

open Set Filter MeasureTheory Topology
open MeasureTheory.ProbabilityMeasure
open DifferentialGeometry
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map.Examples

/-- **Every point of the one-point flow is an `H`-center of every point**: the conjugate heat
kernels are Dirac masses at the unique point, so all variances vanish. -/
theorem pointPair_isHCenter (H : ℝ≥0) (s t : pointPair.times) (hst : s ≤ t)
    (x : pointPair.flow.Slice t) (z : pointPair.flow.Slice s) :
    pointPair.flow.IsHCenter H s t hst x z := by
  have h0 : ∀ a b : pointPair.flow.Slice s, edist a b = 0 := fun a b => by
    rw [show a = b from Subsingleton.elim (α := PUnit) a b, edist_self]
  unfold MetricFlow.IsHCenter
  rw [metricVariance_dirac_left]
  simp only [h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, lintegral_zero]
  exact bot_le

/-- A time of `Q` in a nonempty open subinterval of the window. -/
private theorem exists_mem_Q (Φ : LimitMap pointRealization) {a b : ℝ} (hab : a < b)
    (ha : -1 / 2 ≤ a) (hb : b ≤ 1 / 2) : ∃ w ∈ Φ.Q, w ∈ Ioo a b := by
  obtain ⟨x, hx⟩ := nonempty_Ioo.2 hab
  have hxc : x ∈ closure Φ.Q :=
    Φ.dense (show x ∈ Ioo (-1 / 2 : ℝ) (1 / 2) from ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  obtain ⟨w, hwU, hwQ⟩ := mem_closure_iff.1 hxc _ isOpen_Ioo hx
  exact ⟨w, hwQ, hwU⟩

/-- **Claim 9.23.4(f) for `pointRealization`**: there are limit maps and a time `w < t(x_∞) = 0` of
`Q`, at which the bound of Claim 9.23.4(f) holds. -/
theorem pointRealization_claim_f :
    ∃ Φ : LimitMap pointRealization, ∃ (w : ℝ) (hw : w ∈ Φ.Q) (hlt : w < 0), ∃ Cs : ℝ, 0 < Cs ∧
      wassersteinOnePrimal
        (Measure.dirac (Φ.map w hw ⟨⟨pointLimit.center, pointLimit.center_mem⟩,
          pointRealization.center_mem_space⟩)).toProbabilityMeasure
        (pointPair.flow.kernelProbability ⟨w, mem_univ w⟩ basePoint.time hlt.le
          basePoint.point) ≤ ENNReal.ofReal (Cs * Real.sqrt (0 - w)) := by
  obtain ⟨Φ, -⟩ := pointRealization_exists_limitMap
  obtain ⟨w, hwQ, hw⟩ := exists_mem_Q Φ (show (-1 / 2 : ℝ) < 0 by norm_num) le_rfl
    (by norm_num)
  obtain ⟨Cs, hCs, hf⟩ := Φ.wassersteinOnePrimal_dirac_kernel_center_le
  exact ⟨Φ, w, hwQ, hw.2, Cs, hCs, hf w hwQ hw.2⟩

/-- **Claim 9.23.4(g) for `pointRealization`**, at two distinct times `w₁ < w₂` of `Q` within the
`δ` of the claim and at the centre of the limit domain: every hypothesis is met (the closed balls
are compact in the one-point domain, `M'` is everything, and every point is an `H`-center), and the
conclusion gives every point of `X^∞_{w₂}` as a value of the limit map at `w₂`. -/
theorem pointRealization_claim_g :
    ∃ Φ : LimitMap pointRealization, ∃ (w₁ : ℝ) (_ : w₁ ∈ Φ.Q) (w₂ : ℝ) (h₂ : w₂ ∈ Φ.Q), w₁ < w₂ ∧
      ∀ y₂ : pointPair.flow.Slice ⟨w₂, mem_univ w₂⟩, ∃ p₂, Φ.map w₂ h₂ p₂ = y₂ := by
  obtain ⟨Φ, -, ⟨w₁, h₁⟩, -⟩ := pointRealization_exists_limitMap
  obtain ⟨Cs, δ, -, hδ, hg⟩ := Φ.exists_map_eq_of_isHCenter
  have hw₁ := (Φ.good w₁ h₁).1
  obtain ⟨w₂, h₂, hw₂⟩ := exists_mem_Q Φ (a := w₁) (b := min (w₁ + δ) (1 / 2))
    (lt_min (by linarith) hw₁.2) hw₁.1.le (min_le_right _ _)
  refine ⟨Φ, w₁, h₁, w₂, h₂, hw₂.1, fun y₂ => ?_⟩
  obtain ⟨p₂, hp₂, -⟩ := hg w₁ h₁ w₂ h₂ hw₂.1.le
    (by linarith [hw₂.2.trans_le (min_le_left _ _)])
    ⟨⟨pointLimit.center, pointLimit.center_mem⟩, pointRealization.center_mem_space⟩
    (Set.subsingleton_of_subsingleton.isCompact) (subset_univ _) y₂
    (pointPair_isHCenter 0 _ _ _ _ _)
  exact ⟨p₂, hp₂⟩

/-- `MetricFlow.IsHConcentrated.mono` on the one-point flow: `0`-concentration gives
`1`-concentration. -/
theorem onePoint_isHConcentrated_mono : (MetricFlow.onePoint (univ : Set ℝ)).IsHConcentrated 1 :=
  (MetricFlow.onePoint_isHConcentrated _ 0).mono zero_le_one

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map.Examples

end
