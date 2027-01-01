/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.PositivePackingMass
import RicciFlow.MeasureTheory.Geometry.DisjointBallRadiusSum

/-! Actual good-set packing upper bounds from disjoint coordinate balls. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal
namespace CheegerJiangNaber.NeckGeometry
variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  {n k : ℕ} {δ : ℝ≥0} {η : ℝ} {p : X}

/-- The actual packing mass of a measurable set of positive-radius centers
is bounded by disjoint coordinate-ball volume. Countability is derived from
the neck axioms; image disjointness and containment remain explicit inputs. -/
theorem good_set_mass_le_of_disjoint_image_balls (N : NeckGeometry n k δ η p)
    {G : Set X} (hG : MeasurableSet G)
    (hpositive : G ⊆ range (fun x : PositiveRadiusCenter N.centers N.radius => (x.1 : X)))
    (z : {x : PositiveRadiusCenter N.centers N.radius // (x.1 : X) ∈ G} →
      EuclideanSpace ℝ (Fin k)) {c R : ℝ} (hc : 0 < c) (hR : 0 < R)
    (w : EuclideanSpace ℝ (Fin k))
    (hdisjoint : Pairwise fun i j =>
      Disjoint (Metric.ball (z i) (c * N.radius i.1.1))
        (Metric.ball (z j) (c * N.radius j.1.1)))
    (hsub : ∀ i, Metric.ball (z i) (c * N.radius i.1.1) ⊆ Metric.ball w R) :
    neckPackingMeasure k N.centers N.radius G ≤ ENNReal.ofReal ((R / c) ^ k) := by
  let : Countable (PositiveRadiusCenter N.centers N.radius) := N.countable_positive_centers
  rw [neckPackingMeasure_apply_of_subset_positiveRadiusCenters k N.radius hG hpositive]
  have hs := EuclideanSpace.radius_sum_le_of_disjoint_balls z
    (fun i => (N.radius i.1.1 : ℝ)) (fun i => i.1.property) hc hR w hdisjoint hsub
  simpa only [ENNReal.ofReal_pow (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal] using hs

/-- A positive fraction of the observed packing mass lying in a good set
converts its disjoint coordinate-ball bound into an upper bound for the full
observed mass. No finite total mass is assumed in advance. -/
theorem packing_mass_le_of_good_set_fraction (N : NeckGeometry n k δ η p)
    {G S : Set X} (hG : MeasurableSet G)
    (hpositive : G ⊆ range (fun x : PositiveRadiusCenter N.centers N.radius => (x.1 : X)))
    {a : ℝ} (ha : 0 < a)
    (hfrac : ENNReal.ofReal a * neckPackingMeasure k N.centers N.radius S ≤
      neckPackingMeasure k N.centers N.radius G)
    (z : {x : PositiveRadiusCenter N.centers N.radius // (x.1 : X) ∈ G} →
      EuclideanSpace ℝ (Fin k)) {c R : ℝ} (hc : 0 < c) (hR : 0 < R)
    (w : EuclideanSpace ℝ (Fin k))
    (hdisjoint : Pairwise fun i j =>
      Disjoint (Metric.ball (z i) (c * N.radius i.1.1))
        (Metric.ball (z j) (c * N.radius j.1.1)))
    (hsub : ∀ i, Metric.ball (z i) (c * N.radius i.1.1) ⊆ Metric.ball w R) :
    neckPackingMeasure k N.centers N.radius S ≤ ENNReal.ofReal ((R / c) ^ k / a) := by
  have hs := hfrac.trans (N.good_set_mass_le_of_disjoint_image_balls
    hG hpositive z hc hR w hdisjoint hsub)
  have hm := mul_le_mul' (le_rfl : ENNReal.ofReal a⁻¹ ≤ ENNReal.ofReal a⁻¹) hs
  have he : a⁻¹ * (R / c) ^ k = (R / c) ^ k / a := by rw [div_eq_mul_inv]; ring
  simpa only [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.mpr ha).le,
    inv_mul_cancel₀ ha.ne', ENNReal.ofReal_one, one_mul, he] using hm

end CheegerJiangNaber.NeckGeometry
