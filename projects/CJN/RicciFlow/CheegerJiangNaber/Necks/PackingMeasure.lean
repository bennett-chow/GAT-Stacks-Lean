/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.MeasureTheory.Measure.AtomicGrowth
import RicciFlow.MeasureTheory.Measure.NormalizedHausdorff
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Sum

/-!+# The actual neck packing measure

CJN Definition 2.8 (`d:mu_measure2`) adds the weighted atoms at positive-radius
centers to Hausdorff measure on the zero-radius center set. This module defines
that measure without assuming any of the conclusions of the Neck Structure
Theorem. The full geometric neck predicate is a separate open interface.
-/

noncomputable section
open Set Metric MeasureTheory TopologicalSpace
open scoped ENNReal NNReal MeasureTheory

namespace CheegerJiangNaber
variable {X : Type*} [MetricSpace X]

/-- The zero-radius center set, viewed in the ambient metric space. -/
def zeroRadiusCenters (C : Set X) (r : C → ℝ≥0) : Set X :=
  Subtype.val '' {x : C | r x = 0}

/-- The index type for the atomic part. Excluding zero-radius centers is essential
also when `k = 0`, since `0 ^ 0 = 1`. -/
abbrev PositiveRadiusCenter (C : Set X) (r : C → ℝ≥0) := {x : C // 0 < r x}

theorem isClosed_zeroRadiusCenters {C : Set X} (hC : IsClosed C)
    {r : C → ℝ≥0} (hr : Continuous r) : IsClosed (zeroRadiusCenters C r) :=
  hC.isClosedMap_subtype_val _ (isClosed_eq hr continuous_const)

/-- The disjoint positive-radius balls in condition (n1) force countability.
The factor may be chosen as the paper's `τ_n²`. -/
theorem countable_positiveRadiusCenter [SeparableSpace X] {C : Set X} {r : C → ℝ≥0}
    (τ : ℝ) (hτ : 0 < τ)
    (hd : Pairwise fun x y : PositiveRadiusCenter C r =>
      Disjoint (ball (x.1 : X) (τ * r x.1)) (ball (y.1 : X) (τ * r y.1))) :
    Countable (PositiveRadiusCenter C r) := by
  apply hd.countable_of_isOpen_disjoint (fun _ => isOpen_ball)
  intro x
  exact ⟨(x.1 : X), mem_ball_self (mul_pos hτ x.property)⟩

variable [MeasurableSpace X] [BorelSpace X]

/-- The packing measure of Definition 2.8, with its actual atomic and Hausdorff
parts. The Hausdorff part has Euclidean-volume normalization, as in the paper.
No Ahlfors regularity or rectifiability is built into this definition. -/
def neckPackingMeasure (k : ℕ) (C : Set X) (r : C → ℝ≥0) : Measure X :=
  Measure.sum (fun x : PositiveRadiusCenter C r =>
    (r x.1 : ℝ≥0∞) ^ k • Measure.dirac (x.1 : X)) +
    (normalizedHausdorffMeasure k X).restrict (zeroRadiusCenters C r)

/-- Every positive-radius center retains its prescribed atomic mass, independently
of any possible contribution from the other part of the packing measure. -/
theorem radius_pow_le_neckPackingMeasure_singleton (k : ℕ) {C : Set X}
    (r : C → ℝ≥0) (x : C) (hx : 0 < r x) :
    (r x : ℝ≥0∞) ^ k ≤ neckPackingMeasure k C r {(x : X)} := by
  have hle : (r x : ℝ≥0∞) ^ k • Measure.dirac (x : X) ≤ neckPackingMeasure k C r := by
    apply (Measure.le_sum (fun y : PositiveRadiusCenter C r =>
      (r y.1 : ℝ≥0∞) ^ k • Measure.dirac (y.1 : X)) ⟨x, hx⟩).trans
    apply Measure.le_iff.mpr
    intro s hs
    simp only [neckPackingMeasure, Measure.add_apply]
    exact le_self_add
  simpa using (Measure.le_iff.mp hle) {(x : X)} (measurableSet_singleton _)

theorem neckPackingMeasure_singleton_ne_zero (k : ℕ) {C : Set X}
    (r : C → ℝ≥0) (x : C) (hx : 0 < r x) :
    neckPackingMeasure k C r {(x : X)} ≠ 0 := by
  have hpos : 0 < (r x : ℝ≥0∞) ^ k := by positivity
  exact ne_of_gt (hpos.trans_le (radius_pow_le_neckPackingMeasure_singleton k r x hx))

/-- The literal all-small-scales upper Ahlfors bound is impossible at a positive
radius center when `k > 0`. This is an obstruction to the omitted scale range,
not a disproof of the intended admissible-scale neck theorem. -/
theorem neckPackingMeasure_not_allScale_upperBound {k : ℕ} (hk : 0 < k) {C : Set X}
    (r : C → ℝ≥0) (x : C) (hx : 0 < r x) {R : ℝ} (hR : 0 < R) :
    ¬ ∃ A : ℝ, ∀ s : ℝ, 0 < s → s ≤ R →
      neckPackingMeasure k C r (ball (x : X) s) ≤ ENNReal.ofReal (A * s ^ k) :=
  not_ball_power_bound_of_atom (neckPackingMeasure k C r) (x : X)
    (neckPackingMeasure_singleton_ne_zero k r x hx) hk hR

/-- Total packing mass is exactly the sum of the contents of the removed balls
and the Hausdorff measure of the zero-radius centers. -/
theorem neckPackingMeasure_univ (k : ℕ) (C : Set X) (r : C → ℝ≥0) :
    neckPackingMeasure k C r univ =
      (∑' x : PositiveRadiusCenter C r, (r x.1 : ℝ≥0∞) ^ k) +
        normalizedHausdorffMeasure k X (zeroRadiusCenters C r) := by
  simp [neckPackingMeasure, Measure.sum_apply]

end CheegerJiangNaber
