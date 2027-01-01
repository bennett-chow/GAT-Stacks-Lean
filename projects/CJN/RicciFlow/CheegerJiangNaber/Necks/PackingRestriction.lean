/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.Basic

/-! The atomic part of the actual neck packing measure vanishes on the
zero-radius centers. This separates the Hausdorff and atomic components without
assuming Ahlfors regularity or rectifiability. -/

noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal NNReal

namespace CheegerJiangNaber
variable {X : Type*} [MetricSpace X] {C : Set X} {r : C → ℝ≥0}

omit [MetricSpace X] in
/-- Positive and zero-radius centers are disjoint, also in rank zero. -/
theorem positiveRadiusCenter_not_mem_zeroRadiusCenters (x : PositiveRadiusCenter C r) :
    (x.1 : X) ∉ zeroRadiusCenters C r := by
  rintro ⟨y, hy, heq⟩
  have hyx : y = x.1 := Subtype.ext heq
  rw [hyx] at hy
  exact (ne_of_gt x.property) hy

variable [MeasurableSpace X] [BorelSpace X]

/-- Restricting the packing measure to its zero-radius centers removes all
positive-radius atoms and preserves the exact Hausdorff normalization. -/
theorem neckPackingMeasure_restrict_zeroRadiusCenters (k : ℕ)
    (hC₀ : MeasurableSet (zeroRadiusCenters C r)) :
    (neckPackingMeasure k C r).restrict (zeroRadiusCenters C r) =
      (normalizedHausdorffMeasure k X).restrict (zeroRadiusCenters C r) := by
  ext S hS
  rw [Measure.restrict_apply hS, neckPackingMeasure, Measure.add_apply,
    Measure.sum_apply _ (hS.inter hC₀)]
  have hz : (∑' x : PositiveRadiusCenter C r,
      ((r x.1 : ℝ≥0∞) ^ k • Measure.dirac (x.1 : X))
        (S ∩ zeroRadiusCenters C r)) = 0 := by
    apply ENNReal.tsum_eq_zero.mpr
    intro x
    simp only [Measure.smul_apply, smul_eq_mul]
    simp [positiveRadiusCenter_not_mem_zeroRadiusCenters x]
  rw [hz, zero_add, Measure.restrict_apply (hS.inter hC₀),
    inter_assoc, inter_self, Measure.restrict_apply hS]

/-- On any subset of the zero-radius centers the packing measure is exactly
normalized Hausdorff measure. The evaluated subset need not itself be Borel. -/
theorem neckPackingMeasure_apply_of_subset_zeroRadiusCenters (k : ℕ)
    (hC₀ : MeasurableSet (zeroRadiusCenters C r)) {S : Set X}
    (hS : S ⊆ zeroRadiusCenters C r) :
    neckPackingMeasure k C r S = normalizedHausdorffMeasure k X S := by
  have h := congrArg (fun ν : Measure X => ν S)
    (neckPackingMeasure_restrict_zeroRadiusCenters k hC₀)
  simpa only [Measure.restrict_apply' hC₀, inter_eq_left.mpr hS] using h

namespace NeckGeometry
variable [ProperSpace X] {n k : ℕ} {δ : ℝ≥0} {η : ℝ} {p : X}

/-- The restriction identity for actual geometric neck data, with measurability
derived from local closedness and continuity of its radius function. -/
theorem packing_restrict_zeroCenters (N : NeckGeometry n k δ η p) :
    (neckPackingMeasure k N.centers N.radius).restrict
        (zeroRadiusCenters N.centers N.radius) =
      (normalizedHausdorffMeasure k X).restrict
        (zeroRadiusCenters N.centers N.radius) :=
  neckPackingMeasure_restrict_zeroRadiusCenters k N.measurable_zeroRadiusCenters

end NeckGeometry
end CheegerJiangNaber
