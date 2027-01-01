/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! # Compactness from finitely many compact observations -/
public section
noncomputable section
open Set
open scoped BigOperators

namespace ContinuousLinearMap

/-- A finite weighted norm estimate transfers compactness from the actual
observation maps. No reconstruction map or injectivity is required. -/
theorem isCompactOperator_of_finite_norm_sq_domination
    {ι : Type*} [Fintype ι] {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {Z : ι → Type*} [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace ℝ (Z i)]
    (J : X →L[ℝ] Y) (T : ∀ i, X →L[ℝ] Z i) (C : ι → ℝ)
    (hC : ∀ i, 0 ≤ C i) (hT : ∀ i, IsCompactOperator (T i))
    (hbound : ∀ u, ‖J u‖ ^ 2 ≤ ∑ i, C i * ‖T i u‖ ^ 2) :
    IsCompactOperator J := by
  classical
  let B := Metric.closedBall (0 : X) 1
  let t : X → ∀ i, Z i := fun u i => T i u
  choose K hK hTK using fun i => (hT i).image_closedBall_subset_compact 1
  have htb : TotallyBounded (t '' B) := (isCompact_univ_pi hK).totallyBounded.subset (by
    rintro _ ⟨u, hu, rfl⟩ i _
    exact hTK i ⟨u, hu, rfl⟩)
  let c := ∑ i, C i
  have hc : 0 ≤ c := Finset.sum_nonneg fun i _ => hC i
  let R := 1 + c
  have hR : 0 < R := by dsimp [R]; linarith
  have hd (u v : X) : dist (J u) (J v) ≤ R * dist (t u) (t v) := by
    have hb := hbound (u - v)
    have hs : (∑ i, C i * ‖T i (u - v)‖ ^ 2) ≤ c * dist (t u) (t v) ^ 2 := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hC i)
      rw [map_sub, ← dist_eq_norm]
      exact pow_le_pow_left₀ dist_nonneg (dist_le_pi_dist (t u) (t v) i) 2
    rw [map_sub, ← dist_eq_norm] at hb
    have hr : c ≤ R ^ 2 := by dsimp [R]; nlinarith [sq_nonneg c]
    have hs' := mul_le_mul_of_nonneg_right hr (sq_nonneg (dist (t u) (t v)))
    have hn : 0 ≤ R * dist (t u) (t v) := mul_nonneg hR.le dist_nonneg
    nlinarith [dist_nonneg (x := J u) (y := J v)]
  have hj : TotallyBounded (J '' B) := by
    apply Metric.totallyBounded_iff.mpr
    intro ε hε
    obtain ⟨q, hqt, hq, hnet⟩ :=
      Metric.finite_approx_of_totallyBounded htb (ε / R) (div_pos hε hR)
    let : Fintype q := hq.fintype
    have hp (z : q) : ∃ u ∈ B, t u = z := hqt z.property
    choose u hu htu using hp
    refine ⟨range (fun z : q => J (u z)), finite_range _, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    have hn := hnet (mem_image_of_mem t hv)
    simp only [mem_iUnion, Metric.mem_ball] at hn ⊢
    obtain ⟨z, hz, hdist⟩ := hn
    refine ⟨J (u ⟨z, hz⟩), ⟨⟨z, hz⟩, rfl⟩, ?_⟩
    have he := hd v (u ⟨z, hz⟩)
    rw [htu] at he
    have hlt : R * dist (t v) z < ε := by
      simpa only [mul_comm] using (lt_div_iff₀ hR).mp hdist
    exact he.trans_lt hlt
  exact (isCompactOperator_iff_isCompact_closure_image_closedBall J.toLinearMap
    zero_lt_one).mpr (hj.closure.isCompact_of_isClosed isClosed_closure)

end ContinuousLinearMap
