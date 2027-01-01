/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Strata.Definitions
import Mathlib.Analysis.SpecificLimits.Basic

/-! Countable scale and tolerance reductions for the CJN quantitative strata. -/

noncomputable section
open Set
open scoped NNReal
universe u

namespace Metric
variable {X : Type u} [MetricSpace X] [ProperSpace X]

/-- Any family of lower cutoffs cofinal at zero detects the all-scales stratum. -/
theorem quantitativeStratumLT_zero_eq_iInter_of_cofinal {ι : Type*}
    (k : ℕ) (ε : ℝ) (R : ℝ≥0) (r : ι → ℝ≥0)
    (hr : ∀ s : ℝ≥0, 0 < s → ∃ i, r i ≤ s) :
    quantitativeStratumLT k ε 0 R X = ⋂ i, quantitativeStratumLT k ε (r i) R X := by
  ext x
  simp only [mem_iInter]
  constructor
  · intro hx i
    exact quantitativeStratumLT_mono_radius k ε bot_le R hx
  · intro hx s _ hs hsR
    obtain ⟨i, hi⟩ := hr s hs
    exact hx i s hi hs hsR

/-- A concrete countable intersection suffices for the limiting stratum. -/
theorem quantitativeStratumLT_zero_eq_iInter_invNat (k : ℕ) (ε : ℝ) (R : ℝ≥0) :
    quantitativeStratumLT k ε 0 R X =
      ⋂ j : ℕ, quantitativeStratumLT k ε ((j : ℝ≥0) + 1)⁻¹ R X := by
  apply quantitativeStratumLT_zero_eq_iInter_of_cofinal
  intro s hs
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < (s : ℝ) from hs)
  refine ⟨j, ?_⟩
  exact_mod_cast (show (((j : ℝ) + 1)⁻¹ : ℝ) ≤ s by simpa only [one_div] using hj.le)

/-- The uncountable union over all positive tolerances is a countable union.
This identity uses only monotonicity, not geometric compactness. -/
theorem iUnion_pos_quantitativeStratumLT_eq_invNat (k : ℕ) (r R : ℝ≥0) :
    (⋃ ε : ℝ, ⋃ (_ : 0 < ε), quantitativeStratumLT k ε r R X) =
      ⋃ j : ℕ, quantitativeStratumLT k (1 / ((j : ℝ) + 1)) r R X := by
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨ε, hε, hx⟩
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
    exact ⟨j, quantitativeStratumLT_antitone_tolerance k hj.le r R hx⟩
  · rintro ⟨j, hx⟩
    exact ⟨1 / ((j : ℝ) + 1), by positivity, hx⟩

/-- The same cofinal tolerance sequence works after spatial localization. -/
theorem iUnion_pos_localQuantitativeStratum_eq_invNat (k : ℕ) (r R : ℝ≥0) (p : X) :
    (⋃ ε : ℝ, ⋃ (_ : 0 < ε), localQuantitativeStratum k ε r R p) =
      ⋃ j : ℕ, localQuantitativeStratum k (1 / ((j : ℝ) + 1)) r R p := by
  simp only [localQuantitativeStratum, ← inter_iUnion,
    iUnion_pos_quantitativeStratumLT_eq_invNat]

end Metric
