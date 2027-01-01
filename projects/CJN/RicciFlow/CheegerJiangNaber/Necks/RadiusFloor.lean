/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.Basic
import Mathlib.Topology.Order.Compact

/-! A positive scale floor on interior compact center sets with positive radii. -/

noncomputable section
open Set Metric MeasureTheory Topology
open scoped ENNReal NNReal
namespace CheegerJiangNaber.NeckGeometry
variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  {n k : ℕ} {δ : ℝ≥0} {η : ℝ} {p : X}

/-- Strict positivity of the radius on an interior closed center set supplies
one positive scale floor. Relative closedness is enough on this compact buffer. -/
theorem exists_positive_radius_floor (N : NeckGeometry n k δ η p)
    {R : ℝ} (hR : R < 2)
    (hpos : ∀ x : N.centers, (x : X) ∈ closedBall p R → 0 < N.radius x) :
    ∃ ℓ : ℝ, 0 < ℓ ∧
      ∀ x : N.centers, (x : X) ∈ closedBall p R → ℓ ≤ (N.radius x : ℝ) := by
  let S : Set N.centers := {x | (x : X) ∈ closedBall p R}
  have he : (Subtype.val : N.centers → X) '' S = N.centers ∩ closedBall p R := by
    ext x
    simp only [mem_image, mem_inter_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · rintro ⟨hx, hR⟩
      exact ⟨⟨x, hx⟩, hR, rfl⟩
  have hS : IsCompact S := IsEmbedding.subtypeVal.isCompact_iff.mpr
    (by rw [he]; exact N.compact_centers_inter_closedBall hR)
  by_cases hne : S.Nonempty
  · obtain ⟨x, hx, hmin⟩ := hS.exists_isMinOn hne N.continuous_radius.continuousOn
    refine ⟨N.radius x, by exact_mod_cast hpos x hx, ?_⟩
    intro y hy
    exact_mod_cast hmin hy
  · refine ⟨1, by norm_num, ?_⟩
    intro x hx
    exact False.elim (hne ⟨x, hx⟩)

end CheegerJiangNaber.NeckGeometry
