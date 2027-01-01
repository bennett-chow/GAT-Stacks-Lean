/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Parabolic.Euclidean.Covering.Quantitative
import Mathlib.Tactic

/-! # Quantitative packing for the Euclidean splitting argument

The finite-cover theorem is reused from the pinned DifferentialGeometry
checkout. Separation is non-strict, while the covering balls are open.
-/

set_option autoImplicit false
noncomputable section
open Set

namespace Metric

/-- Each open covering ball contains at most one point of a 2ρ-separated
indexed family. The index set may be empty, and no sign premise is needed
for the covering radius. -/
theorem card_le_card_of_separated_ball_cover
    {X ι : Type*} [PseudoMetricSpace X] [Fintype ι] {v : ι → X}
    {ρ : ℝ} (s : Finset X)
    (hsep : Pairwise (fun i j => 2 * ρ ≤ dist (v i) (v j)))
    (hcover : ∀ i, ∃ c ∈ s, dist (v i) c < ρ) : Fintype.card ι ≤ s.card := by
  classical
  have hex (i : ι) : ∃ c : {x // x ∈ s}, dist (v i) c < ρ := by
    obtain ⟨c, hc, hi⟩ := hcover i
    exact ⟨⟨c, hc⟩, hi⟩
  choose c hc using hex
  have hinj : Function.Injective c := by
    intro i j hij
    by_contra hne
    have hdist : dist (v i) (v j) < 2 * ρ := by
      calc
        _ ≤ dist (v i) (c i) + dist (c i : X) (v j) := dist_triangle _ _ _
        _ < ρ + ρ := add_lt_add (hc i) (by simpa only [hij, dist_comm] using hc j)
        _ = _ := by ring
    exact (not_lt_of_ge (hsep hne)) hdist
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective c hinj

/-- Explicit cardinality bound for a separated bounded family in a finite
dimensional real inner-product space. The zero-dimensional case is included. -/
theorem card_le_ceil_of_norm_le_of_separated
    {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Fintype ι] {v : ι → V} {A ℓ : ℝ}
    (hA : 0 < A) (hℓ : 0 < ℓ) (hv : ∀ i, ‖v i‖ ≤ A)
    (hsep : Pairwise (fun i j => ℓ ≤ dist (v i) (v j))) :
    Fintype.card ι ≤ Nat.ceil ((8 * A / ℓ + 1) ^ Module.finrank ℝ V) := by
  classical
  rcases subsingleton_or_nontrivial V with hsub | hnontrivial
  · let : Subsingleton V := hsub
    have hinj : Function.Injective v := by
      intro i j hij
      by_contra hne
      have hh := hsep hne
      change ℓ ≤ dist (v i) (v j) at hh
      rw [hij, dist_self] at hh
      linarith only [hh, hℓ]
    let : Subsingleton ι := hinj.subsingleton
    have hp : 0 < (8 * A / ℓ + 1) ^ Module.finrank ℝ V := by positivity
    exact (Fintype.card_le_one_iff_subsingleton.mpr inferInstance).trans
      (Nat.succ_le_iff.mpr (Nat.ceil_pos.mpr hp))
  · let : Nontrivial V := hnontrivial
    obtain ⟨s, hcard, hcover⟩ := DifferentialGeometry.Analysis.Parabolic.Euclidean.exists_ball_cover
      (V := V) (x := 0) hA (half_pos hℓ)
    have hvc (i : ι) : ∃ c ∈ s, dist (v i) c < ℓ / 2 := by
      have hball : v i ∈ closedBall (0 : V) A := by
        rw [mem_closedBall, dist_eq_norm, sub_zero]
        exact hv i
      obtain ⟨c, hc⟩ := mem_iUnion.mp (hcover hball)
      obtain ⟨hcs, hdist⟩ := mem_iUnion.mp hc
      exact ⟨c, hcs, hdist⟩
    have hsep' : Pairwise (fun i j => 2 * (ℓ / 2) ≤ dist (v i) (v j)) := by
      simpa only [show 2 * (ℓ / 2) = ℓ by ring] using hsep
    have hh := (card_le_card_of_separated_ball_cover s hsep' hvc).trans hcard
    have he : 4 * A / (ℓ / 2) + 1 = 8 * A / ℓ + 1 := by ring
    simpa only [he] using hh

end Metric
