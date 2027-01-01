/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Topology.MetricSpace.ReducedCutoffTube
import HarmonicMaps.QuantitativeStratification.Symmetry
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.Topology.Bases

/-!
# Actual higher-symmetry witnesses cover the reduced stopping tube

A bounded source supplies the bounded radii required by
Vitali; no small-radius conclusion is inferred. The selected balls retain their
original symmetry certificates. Countability, disjoint tenth-balls and coverage
are proved; content and the production of the per-center failure witnesses are
separate mathematical obligations.
Source: Chow--Jiang--Naber, v61 Chapter9,
`l:annular_decomp:f2_reduced_tube`.
-/

open Set Metric MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace DeGiorgi

private theorem radius_lt_forty_of_source_ball
    {d : ℕ} (hd : 0 < d) {o x : EuclideanSpace ℝ (Fin d)}
    {s : ℝ} (hs : 0 < s) (hsource : ball x (2 * s) ⊆ ball o 20) : s < 40 := by
  let v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ s
  have hv : ‖v‖ = s := by
    simp only [v, EuclideanSpace.single, PiLp.norm_single, Real.norm_of_nonneg hs.le]
  have hx : dist x o < 20 := hsource (mem_ball_self (by positivity))
  have hy : dist (x + v) o < 20 := by
    apply hsource
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hv]
    linarith only [hs]
  have htri := dist_triangle (x + v) o x
  rw [dist_eq_norm (x + v) x, add_sub_cancel_left, hv, dist_comm o x] at htri
  linarith only [hx, hy, htri]

/-- Selecting actual higher-symmetry balls covers a reduced Lipschitz tube
without enlarging those symmetry balls. The original source alone bounds all
selected radii; no radius cap, cover or packing premise is supplied. -/
theorem exists_countable_symmetry_cover_reduced_tube
    {d n : ℕ} (hd : 0 < d) {o : EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball o 20))
    {k : ℕ} {ε : ℝ} {c : EuclideanSpace ℝ (Fin d) → ℝ}
    (hc : LipschitzWith 2 c) {κ : ℝ} (hκ : 4 ≤ κ)
    (T : Set (EuclideanSpace ℝ (Fin d)))
    (s : EuclideanSpace ℝ (Fin d) → ℝ)
    (hcs : ∀ x ∈ T, c x ≤ s x)
    (hsym : ∀ x ∈ T, IsQuantitativelySymmetric hu k ε x (2 * s x)) :
    ∃ J ⊆ T, J.Countable ∧
      J.PairwiseDisjoint (fun x => ball x (s x / 10)) ∧
      T ⊆ ⋃ x ∈ J, ball x (s x / 2) ∧
      (⋃ y ∈ T, closedBall y (c y / κ)) ⊆ ⋃ x ∈ J, ball x (s x) ∧
      ∀ x ∈ J, 0 < s x ∧ s x < 40 ∧
        IsQuantitativelySymmetric hu k ε x (2 * s x) := by
  have hspos (x) (hx : x ∈ T) : 0 < s x := by
    have h := (hsym x hx).1
    linarith only [h]
  have hsbound (x) (hx : x ∈ T) : s x < 40 :=
    radius_lt_forty_of_source_ball hd (hspos x hx) (hsym x hx).2.1
  obtain ⟨J, hJT, hdisj, hcover⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball T
      (fun x => x) (fun x => s x / 10) 4
      (fun x hx => by linarith only [hsbound x hx]) 5 (by norm_num)
  have hcount : J.Countable := hdisj.countable_of_isOpen
    (fun _ _ => isOpen_ball)
    (fun x hx => nonempty_ball.mpr (by have h := hspos x (hJT hx); positivity))
  have hhalf : T ⊆ ⋃ x ∈ J, ball x (s x / 2) := by
    intro y hy
    obtain ⟨x, hx, hsub⟩ := hcover y hy
    refine mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨hx, ?_⟩⟩
    have hmem := hsub (mem_ball_self (by have h := hspos y hy; positivity))
    simpa only [show 5 * (s x / 10) = s x / 2 by ring] using hmem
  refine ⟨J, hJT, hcount, hdisj, hhalf, ?_, ?_⟩
  · intro z hz
    obtain ⟨y, hz⟩ := mem_iUnion.mp hz
    obtain ⟨hy, hzy⟩ := mem_iUnion.mp hz
    obtain ⟨x, hx⟩ := mem_iUnion.mp (hhalf hy)
    obtain ⟨hxJ, hxy⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨hxJ,
      closedBall_cutoff_div_subset_ball_of_mem_half_ball hc hκ
        (hcs x (hJT hxJ)) hxy hzy⟩⟩
  · intro x hx
    exact ⟨hspos x (hJT hx), hsbound x (hJT hx), hsym x (hJT hx)⟩

end DeGiorgi
