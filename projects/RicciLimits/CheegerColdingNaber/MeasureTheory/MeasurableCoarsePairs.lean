/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Tactic

/-! Measurability of fixed-radius coarse pair tests. -/
noncomputable section
open Set Metric MeasureTheory
namespace MeasureTheory

/-- A coarse pair estimate on an open ball is a measurable center condition
when the coefficient is measurable. The tested function itself need not be
continuous or measurable for this closed-parameter-set argument. -/
theorem measurableSet_coarse_pairs_ball
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (F K : X → ℝ) (hK : Measurable K) (R a χ : ℝ) :
    MeasurableSet {z | ∀ x ∈ ball z R, ∀ y ∈ ball z R,
      a < dist x y → |F x - F y| ≤ (K z + χ) * dist x y} := by
  let C : Set (X × ℝ) := {p | ∀ x ∈ ball p.1 R, ∀ y ∈ ball p.1 R,
    a < dist x y → |F x - F y| ≤ (p.2 + χ) * dist x y}
  have heq : C = ⋂ x : X, ⋂ y : X, ⋂ (_ : a < dist x y),
      ({p : X × ℝ | R ≤ dist x p.1} ∪ {p | R ≤ dist y p.1}) ∪
        {p | |F x - F y| ≤ (p.2 + χ) * dist x y} := by
    ext p
    simp only [C, mem_ofPred_eq, mem_iInter, mem_union, mem_ball]
    constructor
    · intro h x y hxy
      by_cases hx : dist x p.1 < R
      · by_cases hy : dist y p.1 < R
        · exact Or.inr (h x hx y hy hxy)
        · exact Or.inl (Or.inr (not_lt.mp hy))
      · exact Or.inl (Or.inl (not_lt.mp hx))
    · intro h x hx y hy hxy
      rcases h x y hxy with (hh | hh) | hh
      · exact False.elim ((not_le_of_gt hx) hh)
      · exact False.elim ((not_le_of_gt hy) hh)
      · exact hh
  have hC : IsClosed C := by
    rw [heq]
    apply isClosed_iInter
    intro x
    apply isClosed_iInter
    intro y
    apply isClosed_iInter
    intro _
    exact ((isClosed_le continuous_const (continuous_const.dist continuous_fst)).union
      (isClosed_le continuous_const (continuous_const.dist continuous_fst))).union
      (isClosed_le continuous_const ((continuous_snd.add_const χ).mul_const (dist x y)))
  exact (measurable_id.prodMk hK) hC.measurableSet
end MeasureTheory
