/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.PackingRestriction

/-! Exact atomic packing mass on sets of positive-radius centers. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal
namespace CheegerJiangNaber
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- On a measurable set of positive-radius centers the actual neck packing
measure is exactly the sum of the prescribed atomic radius powers. The
zero-radius Hausdorff term vanishes by disjointness, including in rank zero. -/
theorem neckPackingMeasure_apply_of_subset_positiveRadiusCenters
    (k : ℕ) {C : Set X} (r : C → ℝ≥0) {S : Set X} (hS : MeasurableSet S)
    (hsub : S ⊆ range (fun x : PositiveRadiusCenter C r => (x.1 : X))) :
    neckPackingMeasure k C r S =
      ∑' x : {x : PositiveRadiusCenter C r // (x.1 : X) ∈ S}, (r x.1.1 : ℝ≥0∞) ^ k := by
  classical
  have hi : S ∩ zeroRadiusCenters C r = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx, hz⟩
    obtain ⟨y, rfl⟩ := hsub hx
    exact positiveRadiusCenter_not_mem_zeroRadiusCenters y hz
  rw [neckPackingMeasure, Measure.add_apply, Measure.sum_apply _ hS,
    Measure.restrict_apply hS, hi, measure_empty, add_zero]
  calc
    _ = ∑' x : PositiveRadiusCenter C r,
        {x : PositiveRadiusCenter C r | (x.1 : X) ∈ S}.indicator
          (fun y => (r y.1 : ℝ≥0∞) ^ k) x := by
      apply tsum_congr
      intro x
      by_cases hx : (x.1 : X) ∈ S <;> simp [hx]
    _ = _ := (tsum_subtype {x : PositiveRadiusCenter C r | (x.1 : X) ∈ S}
      (fun x => (r x.1 : ℝ≥0∞) ^ k)).symm

end CheegerJiangNaber
