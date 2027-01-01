/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.Data.Set.Card

/-! Finite variable-scale body covers with disjoint quarter-balls. -/
noncomputable section
open Set Metric
namespace DifferentialGeometry.FourManifold

/-- A fixed mesh bounds the number of centers of a variable-radius Vitali cover.
The doubled balls cover the set and the closed quarter-balls are pairwise disjoint. -/
theorem exists_finite_body_centers {X : Type*} [PseudoMetricSpace X]
    (A : Set X) (r : X → ℝ) (T : Finset X) {a : ℝ} (ha : 0 < a)
    (hr : ∀ x ∈ A, a ≤ r x ∧ r x ≤ 1)
    (hT : ∀ x ∈ A, ∃ t ∈ T, dist x t ≤ a / 8) :
    ∃ S : Finset X, (S : Set X) ⊆ A ∧ S.card ≤ T.card ∧
      ((S : Set X).PairwiseDisjoint fun x => closedBall x (r x / 4)) ∧
      ∀ y ∈ A, ∃ x ∈ S, dist y x < 2 * r x := by
  classical
  obtain ⟨U, hU, hd, hc⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    A id (fun x => r x / 4) 1 (fun x hx => by linarith [(hr x hx).2]) 5 (by norm_num)
  choose f hmem hnear using fun x : U => hT x (hU x.property)
  let F (x : U) : (T : Set X) := ⟨f x, hmem x⟩
  have hinj : Function.Injective F := by
    intro x y he
    apply Subtype.ext
    by_contra hne
    have he' : f x = f y := congrArg Subtype.val he
    have hx : f x ∈ closedBall x.val (r x / 4) := mem_closedBall.mpr (by
      rw [dist_comm]; linarith [hnear x, (hr x (hU x.property)).1])
    have hy : f x ∈ closedBall y.val (r y / 4) := mem_closedBall.mpr (by
      rw [he', dist_comm]; linarith [hnear y, (hr y (hU y.property)).1])
    exact Set.disjoint_left.mp (hd x.property y.property hne) hx hy
  let : Finite U := Finite.of_injective F hinj
  let : Fintype U := Fintype.ofFinite U
  let H := Set.toFinite U
  refine ⟨H.toFinset, by simpa using hU, ?_, by simpa using hd, ?_⟩
  · simpa using Fintype.card_le_of_injective F hinj
  · intro y hy
    obtain ⟨x, hx, hh⟩ := hc y hy
    have hy' := hh (mem_closedBall_self (show 0 ≤ r y / 4 by linarith [(hr y hy).1]))
    refine ⟨x, H.mem_toFinset.mpr hx, ?_⟩
    have hd' : dist y x ≤ 5 * (r x / 4) := mem_closedBall.mp hy'
    linarith [(hr x (hU hx)).1]

end DifferentialGeometry.FourManifold
