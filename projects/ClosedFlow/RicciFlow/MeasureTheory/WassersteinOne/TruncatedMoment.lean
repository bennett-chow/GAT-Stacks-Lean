/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.MeasureTheory.WassersteinOne.Primal

/-!
# Truncated first moments and infinite transport distance

Truncated first moments `∫ min(d(x₀, ·), R)` move by at most the primal transport distance
(`lintegral_min_edist_le_wassersteinOnePrimal_add`). As a consequence, two mixtures that carry a
component of infinite first moment with different weights are at infinite transport distance
(`wassersteinOnePrimal_eq_top_of_weight_lt`), even when both have infinite first moment.
-/

open MeasureTheory Set
open scoped ENNReal

namespace MeasureTheory.ProbabilityMeasure

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Truncated first moments about a point move by at most the transport distance. -/
theorem lintegral_min_edist_le_wassersteinOnePrimal_add (μ ν : ProbabilityMeasure X) (x₀ : X)
    (R : ℝ≥0∞) :
    ∫⁻ z, min (edist x₀ z) R ∂(ν : Measure X) ≤
      wassersteinOnePrimal μ ν + ∫⁻ z, min (edist x₀ z) R ∂(μ : Measure X) := by
  have hm : Measurable fun z : X => min (edist x₀ z) R :=
    (continuous_const.edist continuous_id).measurable.min measurable_const
  rw [wassersteinOnePrimal, ENNReal.iInf_add]
  refine le_iInf fun q => ?_
  rw [ENNReal.iInf_add]
  refine le_iInf fun hq => ?_
  have hpt (p : X × X) : min (edist x₀ p.2) R ≤ edist p.1 p.2 + min (edist x₀ p.1) R :=
    calc min (edist x₀ p.2) R ≤ min (edist x₀ p.1 + edist p.1 p.2) (R + edist p.1 p.2) :=
          min_le_min (edist_triangle _ _ _) le_self_add
      _ = min (edist x₀ p.1) R + edist p.1 p.2 := min_add_add_right _ _ _
      _ = _ := add_comm _ _
  calc ∫⁻ z, min (edist x₀ z) R ∂(ν : Measure X)
      = ∫⁻ p, min (edist x₀ p.2) R ∂q := by
        rw [← hq.snd_eq, Measure.snd, lintegral_map hm measurable_snd]
    _ ≤ ∫⁻ p, (edist p.1 p.2 + min (edist x₀ p.1) R) ∂q := lintegral_mono hpt
    _ = ∫⁻ p, edist p.1 p.2 ∂q + ∫⁻ p, min (edist x₀ p.1) R ∂q :=
        lintegral_add_right _ (hm.comp measurable_fst)
    _ = _ := by rw [← hq.fst_eq, Measure.fst, lintegral_map hm measurable_fst]

/-- **Heavy components with different weights are infinitely far apart.** Suppose
`μ = a P + (1 - a) M` and `ν ≥ (1 - a') M` with `a' < a`, where `P` has finite first moment and
`M` has infinite first moment. Then `W₁(μ, ν) = ∞`. -/
theorem wassersteinOnePrimal_eq_top_of_weight_lt {μ ν : ProbabilityMeasure X} {x₀ : X}
    {P M : Measure X} [IsFiniteMeasure M] {a a' : ℝ} (haa' : a' < a) (ha : a ≤ 1)
    (hμ : (μ : Measure X) = ENNReal.ofReal a • P + ENNReal.ofReal (1 - a) • M)
    (hν : ENNReal.ofReal (1 - a') • M ≤ (ν : Measure X))
    (hP : ∫⁻ z, edist x₀ z ∂P ≠ ∞) (hM : ∫⁻ z, edist x₀ z ∂M = ∞) :
    wassersteinOnePrimal μ ν = ∞ := by
  by_contra hW
  set B := wassersteinOnePrimal μ ν + ENNReal.ofReal a * ∫⁻ z, edist x₀ z ∂P with hB
  have hBne : B ≠ ∞ := ENNReal.add_ne_top.2 ⟨hW, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hP⟩
  have hδ : ENNReal.ofReal (a - a') ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact sub_pos.2 haa'
  have hmeas (n : ℕ) : Measurable fun z : X => min (edist x₀ z) (n : ℝ≥0∞) :=
    (continuous_const.edist continuous_id).measurable.min measurable_const
  have hbound (n : ℕ) : ∫⁻ z, min (edist x₀ z) (n : ℝ≥0∞) ∂M ≤ B / ENNReal.ofReal (a - a') := by
    set m := ∫⁻ z, min (edist x₀ z) (n : ℝ≥0∞) ∂M with hm
    have hmne : m ≠ ∞ := by
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n)
        (measure_ne_top M univ)) ?_
      exact (lintegral_mono fun z => min_le_right _ _).trans_eq (lintegral_const _)
    have h1 := lintegral_min_edist_le_wassersteinOnePrimal_add μ ν x₀ n
    have h2 : ENNReal.ofReal (1 - a') * m ≤ ∫⁻ z, min (edist x₀ z) (n : ℝ≥0∞) ∂(ν : Measure X) :=
      calc ENNReal.ofReal (1 - a') * m =
          ∫⁻ z, min (edist x₀ z) (n : ℝ≥0∞) ∂(ENNReal.ofReal (1 - a') • M) := by
            rw [lintegral_smul_measure, smul_eq_mul]
        _ ≤ _ := lintegral_mono' hν le_rfl
    have h3 : ∫⁻ z, min (edist x₀ z) (n : ℝ≥0∞) ∂(μ : Measure X) ≤
        ENNReal.ofReal a * ∫⁻ z, edist x₀ z ∂P + ENNReal.ofReal (1 - a) * m := by
      rw [hμ, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul,
        smul_eq_mul]
      exact add_le_add_left (mul_le_mul_right (lintegral_mono fun z => min_le_left _ _) _) _
    have h4 : ENNReal.ofReal (1 - a') * m ≤ B + ENNReal.ofReal (1 - a) * m :=
      calc ENNReal.ofReal (1 - a') * m ≤ _ := h2
        _ ≤ _ := h1
        _ ≤ _ := add_le_add_right h3 _
        _ = _ := (add_assoc _ _ _).symm
    have hsplit : ENNReal.ofReal (1 - a') = ENNReal.ofReal (a - a') + ENNReal.ofReal (1 - a) := by
      rw [← ENNReal.ofReal_add (sub_nonneg.2 haa'.le) (sub_nonneg.2 ha)]
      congr 1
      ring
    rw [hsplit, add_mul] at h4
    have h5 : ENNReal.ofReal (a - a') * m ≤ B :=
      (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmne)).1 h4
    rw [ENNReal.le_div_iff_mul_le (Or.inl hδ) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact h5
  have hsup : ∫⁻ z, edist x₀ z ∂M = ⨆ n : ℕ, ∫⁻ z, min (edist x₀ z) (n : ℝ≥0∞) ∂M := by
    rw [← lintegral_iSup hmeas fun n m hnm z => min_le_min le_rfl (Nat.cast_le.2 hnm)]
    congr with z
    refine le_antisymm ?_ (iSup_le fun n => min_le_left _ _)
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (edist_ne_top x₀ z)
    exact le_iSup_of_le n (le_min le_rfl hn.le)
  have hle : ∫⁻ z, edist x₀ z ∂M ≤ B / ENNReal.ofReal (a - a') := hsup ▸ iSup_le hbound
  rw [hM, top_le_iff] at hle
  exact (ENNReal.div_lt_top hBne hδ).ne hle

end MeasureTheory.ProbabilityMeasure
