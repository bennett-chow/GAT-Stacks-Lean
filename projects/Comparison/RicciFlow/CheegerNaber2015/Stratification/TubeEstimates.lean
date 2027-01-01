/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.Symmetry
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The independent tolerances in Remark 7.6 and the geometric scale transfer in (7.9)–(7.11). -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal NNReal

namespace Metric

variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X]

/-- The tube inequality of (7.5), on an observation set and at radii up to one. -/
def HasQuantitativeStratumTubeBound (μ : Measure X) (U : Set X) (n k : ℕ)
    (ε η C : ℝ) : Prop :=
  ∀ r : ℝ≥0, 0 < r → r ≤ 1 →
    μ (thickening r (quantitativeStratum k ε r X ∩ U)) ≤
      ENNReal.ofReal C * ENNReal.ofReal ((r : ℝ) ^ ((n : ℝ) - k - η))

/-- The single-parameter form of the quantitative stratification bound implies
its two-parameter form, uniformly for all smaller radii, using δ = min(ε,η). -/
theorem hasQuantitativeStratumTubeBound_iff_diagonal (μ : Measure X) (U : Set X) (n k : ℕ) :
    (∀ ε > 0, ∀ η > 0, ∃ C > 0, HasQuantitativeStratumTubeBound μ U n k ε η C) ↔
    (∀ δ > 0, ∃ C > 0, HasQuantitativeStratumTubeBound μ U n k δ δ C) := by
  constructor
  · intro h δ hδ
    exact h δ hδ δ hδ
  intro h ε hε η hη
  obtain ⟨C, hC, hQ⟩ := h (min ε η) (lt_min hε hη)
  refine ⟨C, hC, fun r hr hr1 => ?_⟩
  calc
    _ ≤ _ := measure_mono (thickening_subset_of_subset _ (inter_subset_inter
      (quantitativeStratum_antitone_tolerance k (min_le_left ε η) r) Subset.rfl))
    _ ≤ _ := hQ r hr hr1
    _ ≤ _ := mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge
      (show 0 < (r : ℝ) from hr) (show (r : ℝ) ≤ 1 from hr1)
      (sub_le_sub_left (min_le_right ε η) _))) _

/-- A quantitative stratum bound and the scaled epsilon-regularity implication yield
a tube estimate for the small values of an extended-real geometric radius. The estimate
at large radii uses only the volume in the unit neighborhood of U. -/
theorem volume_thickening_radius_sublevel_le (μ : Measure X) (U : Set X)
    (n k : ℕ) {ε η C V : ℝ} (hQ : HasQuantitativeStratumTubeBound μ U n k ε η C)
    (hV : μ (thickening 1 U) ≤ ENNReal.ofReal V) (hα : 0 ≤ (n : ℝ) - k - η)
    (ρ : X → ℝ≥0∞) (hreg : ∀ x ∈ U, ∀ s : ℝ≥0, 0 < s → s ≤ 1 →
      IsQuantitativelySymmetric (k + 1) ε s x → (s : ℝ≥0∞) / 2 < ρ x)
    (r : ℝ≥0) (hr : 0 < r) (hr1 : r ≤ 1) :
    μ (thickening r (U ∩ {x | ρ x ≤ r})) ≤
      ENNReal.ofReal (max C V) * ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) - k - η)) *
        ENNReal.ofReal ((r : ℝ) ^ ((n : ℝ) - k - η)) := by
  let α := (n : ℝ) - k - η
  have hr1' : (r : ℝ) ≤ 1 := hr1
  have heq : ENNReal.ofReal (((2 * r : ℝ≥0) : ℝ) ^ α) =
      ENNReal.ofReal ((2 : ℝ) ^ α) * ENNReal.ofReal ((r : ℝ) ^ α) := by
    change ENNReal.ofReal (((2 : ℝ) * (r : ℝ)) ^ α) = _
    exact (congrArg ENNReal.ofReal (Real.mul_rpow (x := (2 : ℝ)) (y := (r : ℝ))
      (z := α) (by norm_num) r.property)).trans
      (ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) α))
  change _ ≤ ENNReal.ofReal (max C V) * ENNReal.ofReal ((2 : ℝ) ^ α) *
    ENNReal.ofReal ((r : ℝ) ^ α)
  rw [mul_assoc, ← heq]
  by_cases hsmall : 2 * r ≤ 1
  · have hsub : U ∩ {x | ρ x ≤ r} ⊆ quantitativeStratum k ε (2 * r) X ∩ U := by
      rintro x ⟨hx, hρ⟩
      refine ⟨fun s hs ht => ?_, hx⟩
      have htwo : 0 < 2 * r := by positivity
      have hs' : (r : ℝ≥0∞) * 2 ≤ s := by
        exact_mod_cast (show r * 2 ≤ s by simpa only [mul_comm r] using hs.1)
      have hhalf : (r : ℝ≥0∞) ≤ (s : ℝ≥0∞) / 2 :=
        (ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)).2 hs'
      exact (not_lt_of_ge hρ) (hhalf.trans_lt (hreg x hx s (htwo.trans_le hs.1) hs.2 ht))
    apply (measure_mono ((thickening_subset_of_subset _ hsub).trans
      (thickening_mono (show (r : ℝ) ≤ ((2 * r : ℝ≥0) : ℝ) by push_cast; linarith) _))).trans
    exact (hQ (2 * r) (by positivity) hsmall).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left C V)) _)
  · have hsub := (thickening_subset_of_subset (r : ℝ) (inter_subset_left (t := {x | ρ x ≤ r})
      (s := U))).trans (thickening_mono hr1' U)
    have hone : 1 ≤ ((2 * r : ℝ≥0) : ℝ) := (not_le.mp hsmall).le
    have hpow : 1 ≤ ENNReal.ofReal (((2 * r : ℝ≥0) : ℝ) ^ α) := by
      simpa only [ENNReal.ofReal_one] using
        ENNReal.ofReal_le_ofReal (Real.one_le_rpow hone (show 0 ≤ α from hα))
    calc
      _ ≤ _ := (measure_mono hsub).trans hV
      _ ≤ ENNReal.ofReal (max C V) := ENNReal.ofReal_le_ofReal (le_max_right _ _)
      _ ≤ _ := le_mul_of_one_le_right' hpow

end Metric
