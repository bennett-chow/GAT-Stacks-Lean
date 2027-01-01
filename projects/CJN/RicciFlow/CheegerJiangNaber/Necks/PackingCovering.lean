/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.PackingMeasure
import RicciFlow.Analysis.LinearAlgebra.EllipsoidCoveringSum

/-! Covering radius sums control the actual neck packing measure without duplicate centers. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal
namespace CheegerJiangNaber
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The sum over any injectively selected positive-radius centers in a
measurable set is bounded by its actual neck packing mass. Countability is
not needed for this measure-sum comparison. -/
theorem selected_radius_sum_le_neckPackingMeasure (k : ℕ) {C : Set X}
    (r : C → ℝ≥0) {ι : Type*} (x : ι → PositiveRadiusCenter C r)
    (hx : Function.Injective x) {S : Set X} (hS : MeasurableSet S)
    (hmem : ∀ i, (x i).1.val ∈ S) :
    (∑' i, (r (x i).1 : ℝ≥0∞) ^ k) ≤ neckPackingMeasure k C r S := by
  let a : PositiveRadiusCenter C r → ℝ≥0∞ := fun y =>
    ((r y.1 : ℝ≥0∞) ^ k • Measure.dirac (y.1 : X)) S
  calc
    _ = ∑' i, a (x i) := by
      apply tsum_congr
      intro i
      simp [a, hmem i]
    _ ≤ ∑' y, a y := ENNReal.tsum_comp_le_tsum_of_injective hx a
    _ ≤ neckPackingMeasure k C r S := by
      rw [neckPackingMeasure, Measure.add_apply, Measure.sum_apply _ hS]
      exact le_self_add

/-- A countable inverse-ellipsoid covering by injectively selected actual
positive centers gives a lower bound for the neck packing mass of any
measurable set containing those centers. The zero-radius Hausdorff part is
retained and can only increase that mass. -/
theorem neckPackingMeasure_lower_of_inverseEllipsoid_cover {k : ℕ} {C : Set X}
    (r : C → ℝ≥0) {ι : Type*} [Countable ι]
    (x : ι → PositiveRadiusCenter C r) (hx : Function.Injective x)
    {S : Set X} (hS : MeasurableSet S) (hmem : ∀ i, (x i).1.val ∈ S)
    (A : ι → Matrix (Fin k) (Fin k) ℝ) (z : ι → EuclideanSpace ℝ (Fin k))
    {c R : ℝ} (hc : 0 < c) (hR : 0 < R) (hdet : ∀ i, c ≤ (A i).det)
    (w : EuclideanSpace ℝ (Fin k))
    (hcover : Metric.ball w R ⊆
      ⋃ i, (A i).inverseEllipsoid (z i) (r (x i).1 : ℝ)) :
    ENNReal.ofReal (c * R ^ k) ≤ neckPackingMeasure k C r S := by
  have hs := Matrix.radius_sum_lower_of_inverseEllipsoid_cover A z
    (fun i => (r (x i).1 : ℝ)) (fun i => (x i).property) hc hR hdet w hcover
  have he : (∑' i, ENNReal.ofReal ((r (x i).1 : ℝ) ^ k)) =
      ∑' i, (r (x i).1 : ℝ≥0∞) ^ k := by
    apply tsum_congr
    intro i
    rw [ENNReal.ofReal_pow (r (x i).1).coe_nonneg, ENNReal.ofReal_coe_nnreal]
  exact (hs.trans_eq he).trans (selected_radius_sum_le_neckPackingMeasure k r x hx hS hmem)

end CheegerJiangNaber
