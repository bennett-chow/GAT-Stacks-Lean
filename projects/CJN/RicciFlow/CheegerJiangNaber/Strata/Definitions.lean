/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.Symmetry

/-!+# Quantitative strata with an open upper scale

CJN Definition 1.5 (`d:stratification`) tests the scales `r ≤ s < 1` in the
unit ball. We separate localization from the scale interval, allow an arbitrary
upper scale, and test only positive scales. This also gives the limiting stratum
at `r = 0` without including a degenerate zero-radius test.

`IsQuantitativelySymmetric` uses the inherited compact closed-ball GH distance.
The comparison with the paper's ball notation remains a correspondence
obligation; the change from a closed to an open upper scale is explicit here.
-/

noncomputable section
open Set
open scoped NNReal
universe u

namespace Metric

variable {X : Type u} [MetricSpace X] [ProperSpace X]

/-- Quantitative singular stratum, at positive scales in `[r,R)`, before spatial
localization. `r = 0` gives the all-positive-scales quantitative stratum. -/
def quantitativeStratumLT (k : ℕ) (ε : ℝ) (r R : ℝ≥0) (X : Type u)
    [MetricSpace X] [ProperSpace X] : Set X :=
  {x | ∀ s : ℝ≥0, r ≤ s → 0 < s → s < R →
    ¬ IsQuantitativelySymmetric (k + 1) ε s x}

/-- The localized quantitative stratum on the observation ball of radius `R`. -/
def localQuantitativeStratum (k : ℕ) (ε : ℝ) (r R : ℝ≥0) (p : X) : Set X :=
  ball p R ∩ quantitativeStratumLT k ε r R X

theorem quantitativeStratumLT_antitone_tolerance (k : ℕ) {ε ε' : ℝ}
    (hε : ε ≤ ε') (r R : ℝ≥0) :
    quantitativeStratumLT k ε' r R X ⊆ quantitativeStratumLT k ε r R X := by
  intro x hx s hrs hs hsR hsymm
  exact hx s hrs hs hsR (hsymm.mono hε)

theorem quantitativeStratumLT_mono_radius (k : ℕ) (ε : ℝ) {r r' : ℝ≥0}
    (h : r ≤ r') (R : ℝ≥0) :
    quantitativeStratumLT k ε r R X ⊆ quantitativeStratumLT k ε r' R X := by
  intro x hx s hrs hs hsR
  exact hx s (h.trans hrs) hs hsR

theorem quantitativeStratumLT_antitone_upperScale (k : ℕ) (ε : ℝ) (r : ℝ≥0)
    {R R' : ℝ≥0} (h : R ≤ R') :
    quantitativeStratumLT k ε r R' X ⊆ quantitativeStratumLT k ε r R X := by
  intro x hx s hrs hs hsR
  exact hx s hrs hs (hsR.trans_le h)

/-- The limiting stratum is exactly the intersection over positive lower scales. -/
theorem quantitativeStratumLT_zero_eq_iInter (k : ℕ) (ε : ℝ) (R : ℝ≥0) :
    quantitativeStratumLT k ε 0 R X =
      ⋂ r : ℝ≥0, ⋂ (_ : 0 < r), quantitativeStratumLT k ε r R X := by
  ext x
  simp only [mem_iInter]
  constructor
  · intro hx r _
    exact quantitativeStratumLT_mono_radius k ε bot_le R hx
  · intro hx s _ hs hsR
    exact hx s hs s le_rfl hs hsR

/-- Comparison with the inherited CN2015 closed-upper-scale convention. -/
theorem quantitativeStratum_subset_stratumLT (k : ℕ) (ε : ℝ) (r : ℝ≥0) :
    quantitativeStratum k ε r X ⊆ quantitativeStratumLT k ε r 1 X := by
  intro x hx s hrs _ hs1
  exact hx s ⟨hrs, hs1.le⟩

/-- Strict positivity of GH closeness rules out symmetry at radius zero. -/
theorem not_isQuantitativelySymmetric_zero (k : ℕ) (ε : ℝ) (x : X) :
    ¬ IsQuantitativelySymmetric k ε 0 x := by
  rintro ⟨Z, _, _, h⟩
  have hnonneg : 0 ≤ ghDistClosedBalls x (SplitCone.vertex : SplitCone k Z) 0 :=
    dist_nonneg
  simp only [NNReal.coe_zero, mul_zero] at h
  exact (not_lt_of_ge hnonneg) h

/-- An open interval extending strictly past one controls the old closed interval.
The strict hypothesis on the upper scale records the endpoint difference. -/
theorem quantitativeStratumLT_subset_stratum (k : ℕ) (ε : ℝ) (r : ℝ≥0)
    {R : ℝ≥0} (hR : 1 < R) :
    quantitativeStratumLT k ε r R X ⊆ quantitativeStratum k ε r X := by
  intro x hx s hs
  rcases eq_or_lt_of_le (show 0 ≤ s from bot_le) with hs0 | hs0
  · subst s
    exact not_isQuantitativelySymmetric_zero (k + 1) ε x
  · exact hx s hs.1 hs0 (hs.2.trans_lt hR)

end Metric
