/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.Basic
import RicciFlow.MeasureTheory.Measure.CountableAtomicRestriction

/-! A measure supported on the actual neck centers is controlled by the neck
packing measure once its zero-radius restriction and positive atoms are
controlled. No rectifiability or Minkowski-content estimate is assumed. -/

noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal NNReal

namespace CheegerJiangNaber
variable {X : Type*} {C : Set X} {r : C → ℝ≥0}

/-- Every center has either positive radius or zero radius. -/
theorem centers_eq_positive_range_union_zeroRadiusCenters :
    C = range (fun x : PositiveRadiusCenter C r => (x.1 : X)) ∪ zeroRadiusCenters C r := by
  ext x
  constructor
  · intro hx
    rcases eq_or_lt_of_le (show 0 ≤ r ⟨x, hx⟩ from bot_le) with hr | hr
    · exact Or.inr ⟨⟨x, hx⟩, hr.symm, rfl⟩
    · exact Or.inl ⟨⟨⟨x, hx⟩, hr⟩, rfl⟩
  · rintro (⟨y, rfl⟩ | ⟨y, _, rfl⟩)
    · exact y.1.property
    · exact y.property

namespace NeckGeometry
variable [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  {n k : ℕ} {δ : ℝ≥0} {η : ℝ} {p : X}

/-- The two actual parts of a supported measure give its comparison with neck
packing measure. The countability of positive-radius centers is derived from
the disjoint neck balls, rather than supplied as an extra premise. -/
theorem measure_le_packing_of_zero_and_atoms (N : NeckGeometry n k δ η p)
    (ν : Measure X) (A : ℝ≥0∞) (hsupport : ν N.centersᶜ = 0)
    (hzero : ν.restrict (zeroRadiusCenters N.centers N.radius) ≤
      A • (normalizedHausdorffMeasure k X).restrict (zeroRadiusCenters N.centers N.radius))
    (hatom : ∀ x : PositiveRadiusCenter N.centers N.radius,
      ν {(x.1 : X)} ≤ A * (N.radius x.1 : ℝ≥0∞) ^ k) :
    ν ≤ A • neckPackingMeasure k N.centers N.radius := by
  let : Countable (PositiveRadiusCenter N.centers N.radius) := N.countable_positive_centers
  let f := fun x : PositiveRadiusCenter N.centers N.radius => (x.1 : X)
  let P := Measure.sum (fun x : PositiveRadiusCenter N.centers N.radius =>
    (N.radius x.1 : ℝ≥0∞) ^ k • Measure.dirac (x.1 : X))
  have hP : ν.restrict (range f) ≤ A • P := by
    have h := Measure.restrict_range_le_sum_smul_dirac ν f
      (fun x => A * (N.radius x.1 : ℝ≥0∞) ^ k) hatom
    apply h.trans_eq
    ext S hS
    simp only [P, Measure.sum_apply _ hS, Measure.smul_apply, smul_eq_mul]
    simp_rw [mul_assoc]
    exact ENNReal.tsum_mul_left
  have hnull : ν.restrict N.centersᶜ = 0 := Measure.restrict_eq_zero.mpr hsupport
  have hν : ν.restrict N.centers = ν := by
    simpa only [hnull, add_zero] using
      (Measure.restrict_add_restrict_compl (μ := ν) N.measurable_centers)
  calc
    ν = ν.restrict N.centers := hν.symm
    _ ≤ ν.restrict (range f) + ν.restrict (zeroRadiusCenters N.centers N.radius) := by
      conv_lhs =>
        rw [centers_eq_positive_range_union_zeroRadiusCenters (C := N.centers) (r := N.radius)]
      exact Measure.restrict_union_le _ _
    _ ≤ A • P + A • (normalizedHausdorffMeasure k X).restrict
        (zeroRadiusCenters N.centers N.radius) := add_le_add hP hzero
    _ = A • neckPackingMeasure k N.centers N.radius := by
      rw [← smul_add]
      rfl

end NeckGeometry
end CheegerJiangNaber
