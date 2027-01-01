/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.VolumeScales.Counting
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Packing a set with few occupied annular scales, as in (8.28)–(8.37) -/
noncomputable section
open Set Metric
namespace DifferentialGeometry.FourManifold
open VolumeScales
variable {X : Type*} [PseudoMetricSpace X]

/-- A finite cover of a cluster bounds its size by its overlap-counted child sizes. -/
private theorem card_le_cover_mul {A T : Finset X} {s : ℝ} {L : ℕ}
    (hcov : ∀ x ∈ A, ∃ t ∈ T, dist x t ≤ s)
    (hsmall : ∀ t ∈ T, (A.filter fun x => dist x t ≤ s).card ≤ L) : A.card ≤ T.card * L := by
  classical
  apply (Finset.card_le_card (t := T.biUnion (fun t => A.filter fun x => dist x t ≤ s)) ?_).trans
    (Finset.card_biUnion_le_card_mul _ _ _ hsmall)
  intro x hx
  obtain ⟨t, ht, hxt⟩ := hcov x hx
  exact Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_filter.mpr ⟨hx, hxt⟩⟩

/-- If the next dyadic ball cannot contain the whole cluster by diameter, every point in
the cluster sees another point in the present annulus. Thus every branch spends one of
its pointwise exceptional scales before introducing any multiplicity. -/
theorem card_le_of_few_annular_scales {S : Finset X} (bad : X → Finset ℕ) {J B N : ℕ}
    (hB : 1 ≤ B) {a ρ : ℝ} (ha₁ : a ≤ 1 / 4)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y < 2)
    (hsep : (S : Set X).Pairwise fun x y => ρ ≤ dist x y)
    (hstop : 2 * (a * dyadicRadius J) < ρ)
    (hcover : ∀ j ≤ J, ∀ o : X, ∃ T : Finset X, T.card ≤ B ∧
      ∀ x, dist x o < 2 * dyadicRadius j → ∃ t ∈ T, dist x t ≤ a * dyadicRadius j)
    (hocc : ∀ j < J, ∀ x ∈ S, ∀ y ∈ S, dyadicRadius j / 2 ≤ dist x y →
      dist x y < 2 * dyadicRadius j → j ∈ bad x)
    (hcount : ∀ x ∈ S, (bad x).card ≤ N) : S.card ≤ B ^ (N+1) := by
  classical
  let tail (x : X) (j : ℕ) := (bad x).filter (j ≤ ·)
  have hmono (x : X) (j : ℕ) : tail x (j+1) ⊆ tail x j := by
    intro i hi
    obtain ⟨hb, hj⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hb, by omega⟩
  have solve (l j : ℕ) (H : j+l=J) (A : Finset X) (hA : A ⊆ S)
      (D : ∀ x ∈ A, ∀ y ∈ A, dist x y < 2 * dyadicRadius j)
      (b : ℕ) (K : ∀ x ∈ A, (tail x j).card ≤ b) : A.card ≤ B^(b+1) := by
    induction l generalizing j A b with
    | zero =>
      have hj : j = J := by omega
      subst j
      rcases A.eq_empty_or_nonempty with h0 | ⟨o, ho⟩
      · simp [h0]
      obtain ⟨T, hT, ht⟩ := hcover J le_rfl o
      have h1 : A.card ≤ T.card * 1 := by
        apply card_le_cover_mul (fun x hx => ht x (D x hx o ho))
        intro t _
        apply Finset.card_le_one.mpr
        intro x hx y hy
        obtain ⟨hxA, hxt⟩ := Finset.mem_filter.mp hx
        obtain ⟨hyA, hyt⟩ := Finset.mem_filter.mp hy
        by_contra hn
        have hh := dist_triangle x t y
        rw [dist_comm t y] at hh
        linarith [hsep (hA hxA) (hA hyA) hn]
      rw [Nat.mul_one] at h1
      exact (h1.trans hT).trans (by simpa using Nat.pow_le_pow_right hB (show 1 ≤ b + 1 by omega))
    | succ l ih =>
      have hj : j < J := by omega
      have hnext : 2 * dyadicRadius (j+1) = dyadicRadius j := by
        unfold dyadicRadius; rw [pow_succ]; ring
      by_cases noBranch : ∀ x ∈ A, ∀ y ∈ A, dist x y < dyadicRadius j
      · exact ih (j+1) (by omega) A hA (fun x hx y hy => hnext ▸ noBranch x hx y hy)
          b (fun x hx => (Finset.card_le_card (hmono x j)).trans (K x hx))
      push Not at noBranch
      obtain ⟨v, hv, w, hw, hd⟩ := noBranch
      have charge (x : X) (hx : x ∈ A) : j ∈ bad x := by
        by_cases hfar : dyadicRadius j / 2 ≤ dist x v
        · exact hocc j hj x (hA hx) v (hA hv) hfar (D x hx v hv)
        · have htri := dist_triangle v x w
          rw [dist_comm v x] at htri
          exact hocc j hj x (hA hx) w (hA hw) (by linarith) (D x hx w hw)
      have drop (x : X) (hx : x ∈ A) : (tail x (j+1)).card < b := by
        refine (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hmono x j, ?_⟩)).trans_le (K x hx)
        intro heq
        have hmem : j ∈ tail x j := Finset.mem_filter.mpr ⟨charge x hx, le_rfl⟩
        rw [← heq] at hmem
        exact (Nat.not_succ_le_self j) (Finset.mem_filter.mp hmem).2
      cases b with
      | zero => exact (Nat.not_lt_zero _ (drop v hv)).elim
      | succ b =>
        obtain ⟨T, hT, ht⟩ := hcover j hj.le v
        have hC : A.card ≤ T.card * B^(b+1) := by
          apply card_le_cover_mul (fun x hx => ht x (D x hx v hv))
          intro t _
          let F := A.filter fun x => dist x t ≤ a * dyadicRadius j
          have hFA : F ⊆ A := Finset.filter_subset ..
          apply ih (j+1) (by omega) F (hFA.trans hA) _ b
            (fun x hx => Nat.le_of_lt_succ (drop x (hFA hx)))
          intro x hx y hy
          rw [hnext]
          have htxy := dist_triangle x t y
          rw [dist_comm t y] at htxy
          have hx' := (Finset.mem_filter.mp hx).2
          have hy' := (Finset.mem_filter.mp hy).2
          have hpos := dyadicRadius_pos j
          nlinarith [mul_le_mul_of_nonneg_right ha₁ hpos.le]
        exact hC.trans (by rw [pow_succ B (b+1), Nat.mul_comm]; exact Nat.mul_le_mul_left _ hT)
  exact solve J 0 (by omega) S (Finset.Subset.refl _) (by simpa [dyadicRadius] using hdiam) N
    fun x hx => (Finset.card_le_card (Finset.filter_subset ..)).trans (hcount x hx)

end DifferentialGeometry.FourManifold
