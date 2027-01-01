/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.Strata
import HarmonicMaps.Topology.MetricSpace.AssignedBallCover
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Covering surplus carrier points by actual symmetry balls

Points of a packing-controlled carrier outside the
actual quantitative stratum have a genuine higher-symmetry radius. Half those
radii admit an exact assigned-radius cover. No finer symmetry tolerance,
arbitrarily small good scales or recursive annular conclusion is asserted.

Source: V115 Chapter9 `t:annulus_decomposition:annulus_decomposition`, first
displayed cover and item (2); Chapter5 `d:quant_strat:quant_strat`.
-/

open Set Metric MeasureTheory
open scoped ENNReal
noncomputable section
namespace DeGiorgi

/-- Surplus points of an actual packing-controlled carrier have a countable
cover by balls whose doubled balls are symmetric for the original witness.
The selected centers remain on the carrier, so existing mixed packing that
already includes this carrier also includes the new centers. -/
theorem exists_countable_symmetric_ball_cover_of_carrier_packing
    {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω)
    (o : EuclideanSpace ℝ (Fin d)) (Z : Set (EuclideanSpace ℝ (Fin d)))
    (k : ℕ) (ε : ℝ) (C : ℝ≥0∞)
    (hpacking : ∀ {I : Type} (x : I → EuclideanSpace ℝ (Fin d)) (s : I → ℝ),
      Pairwise (fun i j => Disjoint (ball (x i) (s i)) (ball (x j) (s j))) →
      (∀ i, (ball (x i) (s i / 2) ∩ Z).Nonempty) →
      (∀ i, ball (x i) (s i) ⊆ ball o 4) →
      ∑' i, ENNReal.ofReal (s i) ^ k ≤ C) :
    ∃ N : ℕ, N ≤ 5 ^ d ∧
      ∃ r : EuclideanSpace ℝ (Fin d) → ℝ,
      ∃ J : Fin N → Set (EuclideanSpace ℝ (Fin d)),
        (∀ i, J i ⊆ (Z ∩ ball o 1) \ quantitativeStratum hu (ball o 1) k ε ∧
          (J i).Countable ∧
          (J i).PairwiseDisjoint (fun x => closedBall x (r x))) ∧
        Countable (Σ i : Fin N, {x // x ∈ J i}) ∧
        (∀ i, ∀ x ∈ J i, 0 < r x ∧ r x < 1 / 2 ∧
          ball x (2 * r x) ⊆ Ω ∧
          IsQuantitativelySymmetric hu (k + 1) ε x (2 * r x)) ∧
        (Z ∩ ball o 1) \ quantitativeStratum hu (ball o 1) k ε ⊆
          ⋃ i, ⋃ x ∈ J i, ball x (r x) ∧
        Z ∩ ball o 1 ⊆ quantitativeStratum hu (ball o 1) k ε ∪
          ⋃ i, ⋃ x ∈ J i, ball x (r x) ∧
        (∑' p : Σ i : Fin N, {x // x ∈ J i},
          ENNReal.ofReal (r p.2.1) ^ k) ≤ (5 : ℝ≥0∞) ^ d * C := by
  classical
  let S := (Z ∩ ball o 1) \ quantitativeStratum hu (ball o 1) k ε
  have hgood (x : EuclideanSpace ℝ (Fin d)) :
      ∃ s : ℝ, x ∈ S → 0 < s ∧ s < 1 ∧
        IsQuantitativelySymmetric hu (k + 1) ε x s := by
    by_cases hx : x ∈ S
    · have hex : ∃ s : ℝ, 0 < s ∧ s < 1 ∧
          IsQuantitativelySymmetric hu (k + 1) ε x s := by
        by_contra hn
        apply hx.2
        refine ⟨hx.1.2, ?_⟩
        intro s hs hs1 hsym
        exact hn ⟨s, hs, hs1, hsym⟩
      obtain ⟨s, hs, hs1, hsym⟩ := hex
      exact ⟨s, fun _ => ⟨hs, hs1, hsym⟩⟩
    · exact ⟨1, fun hx' => (hx hx').elim⟩
  choose s hs using hgood
  let r := fun x => s x / 2
  have hrad (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ S) :
      0 < r x ∧ r x < 1 / 2 ∧
        ball x (2 * r x) ⊆ Ω ∧
        IsQuantitativelySymmetric hu (k + 1) ε x (2 * r x) := by
    obtain ⟨hpos, hlt, hsym⟩ := hs x hx
    have hscale : 2 * r x = s x := by dsimp only [r]; ring
    refine ⟨by dsimp only [r]; positivity,
      by dsimp only [r]; linarith only [hlt], ?_, ?_⟩
    · rw [hscale]
      exact hsym.2.1
    · rwa [hscale]
  obtain ⟨N, hN, hcovering⟩ :=
    Metric.exists_countable_disjoint_ball_cover_of_bounded_radii
      (E := EuclideanSpace ℝ (Fin d))
  obtain ⟨J, hJ, hcover⟩ := hcovering S r (1 / 2)
    (fun x hx => (hrad x hx).1) (fun x hx => (hrad x hx).2.1.le)
  have hNd : N ≤ 5 ^ d := by simpa only [finrank_euclideanSpace_fin] using hN
  let : ∀ i : Fin N, Countable {x // x ∈ J i} := fun i => (hJ i).2.1.to_subtype
  have hcolor (i : Fin N) :
      (∑' x : {x // x ∈ J i}, ENNReal.ofReal (r x.1) ^ k) ≤ C := by
    apply hpacking (fun x : {x // x ∈ J i} => x.1) (fun x => r x.1)
    · intro x y hxy
      have hne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
      exact ((hJ i).2.2 x.property y.property hne).mono
        ball_subset_closedBall ball_subset_closedBall
    · intro x
      have hxS := (hJ i).1 x.property
      refine ⟨x.1, ?_, hxS.1.1⟩
      exact mem_ball_self (by have hh := (hrad x.1 hxS).1; positivity)
    · intro x
      have hxS := (hJ i).1 x.property
      have hx1 : dist x.1 o < 1 := hxS.1.2
      have hrhalf := (hrad x.1 hxS).2.1
      exact Metric.ball_subset_ball' (by linarith only [hx1, hrhalf])
  refine ⟨N, hNd, r, J, hJ, inferInstance, ?_, hcover, ?_, ?_⟩
  · intro i x hx
    exact hrad x ((hJ i).1 hx)
  · intro x hx
    by_cases hxs : x ∈ quantitativeStratum hu (ball o 1) k ε
    · exact Or.inl hxs
    · exact Or.inr (hcover ⟨hx, hxs⟩)
  · rw [ENNReal.tsum_sigma']
    calc
      _ ≤ ∑' _i : Fin N, C := ENNReal.tsum_le_tsum hcolor
      _ = (N : ℝ≥0∞) * C := by simp [tsum_fintype]
      _ ≤ (5 : ℝ≥0∞) ^ d * C :=
        mul_le_mul' (by exact_mod_cast hNd) le_rfl

end DeGiorgi
end
