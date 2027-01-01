/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.WorldlineComposition
import Mathlib.Topology.UnitInterval

/-! # Propagating local curvature-rank comparisons along an actual worldline -/
open Set
namespace RicciFlow.VolumeDichotomy
open RicciFlow.Geometry RicciFlow.Geometry.RicciFlowSpacetime

/-- Local comparison in a neighborhood of every point on a closed real
interval compares both endpoints, including at jump times of the rank. -/
theorem le_endpoints_of_locally_monotoneOn {A : Type*} [Preorder A] (f : ℝ → A)
    {a b : ℝ} (hab : a ≤ b)
    (hl : ∀ t ∈ Icc a b, ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧ MonotoneOn f (U ∩ Icc a b)) :
    f a ≤ f b := by
  choose U ho hm hmono using fun t : Icc a b => hl t t.2
  let c := fun t : Icc a b => (Subtype.val : Icc a b → ℝ) ⁻¹' U t
  obtain ⟨p,h₀,hp,⟨m,hm'⟩,hseg⟩ := exists_monotone_Icc_subset_open_cover_Icc hab
    (c := c) (fun t => (ho t).preimage continuous_subtype_val)
    (fun t _ => mem_iUnion.mpr ⟨t,hm t⟩)
  have hadj (n : ℕ) : f (p n) ≤ f (p (n+1)) := by
    obtain ⟨i,hi⟩ := hseg n
    have he := hp (Nat.le_succ n)
    exact hmono i ⟨hi (left_mem_Icc.mpr he),(p n).2⟩
      ⟨hi (right_mem_Icc.mpr he),(p (n+1)).2⟩ he
  simpa only [h₀,hm' m le_rfl] using (monotone_nat_of_le_succ hadj) (Nat.zero_le m)

/-- The cocycle for the maximal survival map glues rank monotonicity proved in
small cylinders. Any actual forward-surviving worldline segment inherits it. -/
theorem worldline_rank_le_of_local_comparisons
    {I : Set ℝ} {X : Type*} [TopologicalSpace X] (S : RicciFlowSpacetime I X)
    (rank : X → ℕ) (hl : ∀ y : X, ∃ U : Set ℝ, IsOpen U ∧ S.time y ∈ U ∧
      MonotoneOn (fun r => rank (S.survivalPoint y r)) (U ∩ S.survivalTimes y))
    (x : X) {a b : ℝ} (hab : a ≤ b)
    (ha : a ∈ S.survivalTimes x) (hb : b ∈ S.survivalTimes x) :
    rank (S.survivalPoint x a) ≤ rank (S.survivalPoint x b) := by
  have hS := (S.ordConnected_survivalTimes x).out ha hb
  apply le_endpoints_of_locally_monotoneOn (fun r => rank (S.survivalPoint x r)) hab
  intro t ht
  have ht' := hS ht
  let y := S.survivalPoint x t
  obtain ⟨U,ho,hU,hm⟩ := hl y
  have he : S.survivalTimes x = S.survivalTimes y :=
    worldline_survivalTimes_eq (S.survivesTo_survivalPoint ht')
  refine ⟨U,ho,S.time_survivalPoint ht' ▸ hU,?_⟩
  intro s hs r hr hsr
  have hsr' := hm ⟨hs.1,he ▸ hS hs.2⟩ ⟨hr.1,he ▸ hS hr.2⟩ hsr
  simpa only [y,worldline_survivalPoint_compose ht' (hS hs.2),
    worldline_survivalPoint_compose ht' (hS hr.2)] using hsr'

end RicciFlow.VolumeDichotomy
