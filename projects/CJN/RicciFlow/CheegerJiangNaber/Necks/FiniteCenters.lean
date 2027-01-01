/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.CoordinateBallSeparation
import RicciFlow.Geometry.Metric.SeparatedFinite
import RicciFlow.CheegerNaber2015.Laplacian.MeasureTheory.MetricPacking

/-! Finite center sets and quantitative cardinal bounds under an actual positive radius floor. -/

noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal NNReal
namespace CheegerJiangNaber.NeckGeometry
variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  {n k : ℕ} {δ : ℝ≥0} {η : ℝ} {p : X}

/-- A common positive radius floor makes the actual neck centers finite,
using their uniform separation inside a compact ambient closed ball. Their
relative closedness is not mistaken for ambient compactness. -/
theorem finite_centers_of_positive_radius_floor (N : NeckGeometry n k δ η p)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hfloor : ∀ x : N.centers, ℓ ≤ (N.radius x : ℝ)) :
    N.centers.Finite := by
  have hτ : 0 < (neckTau n : ℝ) := by exact_mod_cast neckTau_pos n
  apply Set.finite_of_subset_compact_of_dist_separation (isCompact_closedBall p 2)
    (N.centers_subset.trans ball_subset_closedBall) (mul_pos (sq_pos_of_pos hτ) hℓ)
  intro x hx y hy hxy
  have hypos : 0 < N.radius ⟨y, hy⟩ := by exact_mod_cast hℓ.trans_le (hfloor ⟨y, hy⟩)
  have hsep := N.scaled_radius_le_dist_of_positive_center ⟨x, hx⟩ ⟨⟨y, hy⟩, hypos⟩
    (fun h => hxy (congrArg Subtype.val h))
  exact (mul_le_mul_of_nonneg_left (hfloor ⟨x, hx⟩) (sq_nonneg _)).trans hsep

/-- A positive radius floor and relative growth of any actual positive,
locally finite measure give a quantitative bound for the complete center set.
No absolute noncollapse or packing-measure bound is assumed. -/
theorem card_centers_le_of_radius_floor (N : NeckGeometry n k δ η p)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hfloor : ∀ x : N.centers, ℓ ≤ (N.radius x : ℝ))
    (μ : Measure X) [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ] {D : ℝ≥0}
    (hgrowth : ∀ x, μ (closedBall x (2 + (neckTau n : ℝ) ^ 2 * ℓ)) ≤
      (D : ℝ≥0∞) * μ (closedBall x ((neckTau n : ℝ) ^ 2 * ℓ / 3))) :
    (Nat.card N.centers : ℝ≥0∞) ≤ (D : ℝ≥0∞) ^ 2 := by
  classical
  have hfin := N.finite_centers_of_positive_radius_floor hℓ hfloor
  let s := hfin.toFinset
  have hs : (s : Set X) = N.centers := hfin.coe_toFinset
  rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card N.centers hfin]
  let σ := (neckTau n : ℝ) ^ 2 * ℓ
  have hτ : 0 < (neckTau n : ℝ) := by exact_mod_cast neckTau_pos n
  have hσ : 0 < σ := mul_pos (sq_pos_of_pos hτ) hℓ
  have he : (2 / σ + 1) * σ = 2 + σ := by field_simp
  apply MeasureTheory.card_le_of_separated_subset_closedBall_of_measure_growth
    μ hσ (A := 2 / σ) (fun x => by simpa only [he] using hgrowth x) p s
  · intro x hx
    have hxC : x ∈ N.centers := hs ▸ hx
    have hd : dist x p < 2 := N.centers_subset hxC
    have he' : (2 / σ) * σ = 2 := div_mul_cancel₀ _ hσ.ne'
    rw [he']
    exact hd.le
  · intro x hx y hy hxy
    have hxC : x ∈ N.centers := hs ▸ hx
    have hyC : y ∈ N.centers := hs ▸ hy
    have hypos : 0 < N.radius ⟨y, hyC⟩ := by exact_mod_cast hℓ.trans_le (hfloor ⟨y, hyC⟩)
    have hd := N.scaled_radius_le_dist_of_positive_center ⟨x, hxC⟩ ⟨⟨y, hyC⟩, hypos⟩
      (fun h => hxy (congrArg Subtype.val h))
    exact (mul_le_mul_of_nonneg_left (hfloor ⟨x, hxC⟩) (sq_nonneg _)).trans hd

end CheegerJiangNaber.NeckGeometry
