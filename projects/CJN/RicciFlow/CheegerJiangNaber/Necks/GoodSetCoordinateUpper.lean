/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.GoodSetPackingUpper
import RicciFlow.CheegerJiangNaber.Necks.CoordinateBallContainment

/-! Actual unit-scale upper packing bounds from good-set coordinate control. -/

noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal NNReal
namespace CheegerJiangNaber

/-- An explicit dimension-only upper packing constant for the good-set route. -/
def neckPackingUpperConstant (n : ℕ) : ℝ :=
  2 * (5 / (neckTau n : ℝ) ^ 3) ^ n

theorem neckPackingUpperConstant_pos (n : ℕ) : 0 < neckPackingUpperConstant n := by
  have hτ : 0 < (neckTau n : ℝ) := by exact_mod_cast neckTau_pos n
  unfold neckPackingUpperConstant
  positivity

namespace NeckGeometry
variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  {n k : ℕ} {δ : ℝ≥0} {η : ℝ} {p : X}

/-- Good-set mass and actual coordinate distance bounds imply the upper
packing estimate. Image disjointness and containment are derived from the
neck geometry and the positive base radius at most one. -/
theorem packing_mass_le_of_good_set_coordinate_control
    (N : NeckGeometry n k δ η p) (hn : 0 < n)
    (hbase0 : 0 < N.radius ⟨p, N.base_mem⟩)
    (hbase1 : N.radius ⟨p, N.base_mem⟩ ≤ 1)
    {G S : Set X} (hG : MeasurableSet G)
    (hpositive : G ⊆ range (fun x : PositiveRadiusCenter N.centers N.radius => (x.1 : X)))
    (hinside : G ⊆ ball p (15 / 8)) {a : ℝ} (ha : 0 < a)
    (hfrac : ENNReal.ofReal a * neckPackingMeasure k N.centers N.radius S ≤
      neckPackingMeasure k N.centers N.radius G)
    (f : X → EuclideanSpace ℝ (Fin k))
    (hlower : ∀ x ∈ G, ∀ y ∈ G, dist x y ≤ 2 * dist (f x) (f y))
    (hupper : ∀ x ∈ G, dist (f x) (f p) ≤ 2 * dist x p) :
    neckPackingMeasure k N.centers N.radius S ≤
      ENNReal.ofReal ((5 / (neckTau n : ℝ) ^ 3) ^ k / a) := by
  let J := {x : PositiveRadiusCenter N.centers N.radius // (x.1 : X) ∈ G}
  let x : J → PositiveRadiusCenter N.centers N.radius := Subtype.val
  have hτ : 0 < (neckTau n : ℝ) := by exact_mod_cast neckTau_pos n
  apply N.packing_mass_le_of_good_set_fraction hG hpositive ha hfrac
    (fun i : J => f (x i).1) (pow_pos hτ 3) (by norm_num) (f p)
  · exact N.neck_coordinate_balls_disjoint hn x Subtype.val_injective f
      (fun i j => hlower _ i.property _ j.property)
  · intro i
    exact N.coordinate_ball_subset_ball_five hn hbase0 hbase1 f i.1.1
      (hinside i.property) (hupper _ i.property)

/-- A good set carrying at least half the observed mass gives one explicit
upper constant depending only on dimension, for every rank at most n. -/
theorem packing_mass_le_dimensional_of_good_set
    (N : NeckGeometry n k δ η p) (hn : 0 < n) (hkn : k ≤ n)
    (hbase0 : 0 < N.radius ⟨p, N.base_mem⟩)
    (hbase1 : N.radius ⟨p, N.base_mem⟩ ≤ 1)
    {G S : Set X} (hG : MeasurableSet G)
    (hpositive : G ⊆ range (fun x : PositiveRadiusCenter N.centers N.radius => (x.1 : X)))
    (hinside : G ⊆ ball p (15 / 8))
    (hfrac : ENNReal.ofReal (1 / 2) * neckPackingMeasure k N.centers N.radius S ≤
      neckPackingMeasure k N.centers N.radius G)
    (f : X → EuclideanSpace ℝ (Fin k))
    (hlower : ∀ x ∈ G, ∀ y ∈ G, dist x y ≤ 2 * dist (f x) (f y))
    (hupper : ∀ x ∈ G, dist (f x) (f p) ≤ 2 * dist x p) :
    neckPackingMeasure k N.centers N.radius S ≤ ENNReal.ofReal (neckPackingUpperConstant n) := by
  have hh := N.packing_mass_le_of_good_set_coordinate_control hn hbase0 hbase1
    hG hpositive hinside (by norm_num : (0 : ℝ) < 1 / 2) hfrac f hlower hupper
  apply hh.trans (ENNReal.ofReal_le_ofReal ?_)
  have hτ : 0 < (neckTau n : ℝ) := by exact_mod_cast neckTau_pos n
  have hτsmall := neckTau_lt_one_div_thousand hn
  have ht : (neckTau n : ℝ) ^ 3 ≤ 1 := pow_le_one₀ hτ.le (by linarith)
  have hb : (1 : ℝ) ≤ 5 / (neckTau n : ℝ) ^ 3 :=
    (le_div_iff₀ (pow_pos hτ 3)).mpr (by linarith)
  have hp := pow_le_pow_right₀ hb hkn
  unfold neckPackingUpperConstant
  linarith

end NeckGeometry
end CheegerJiangNaber
