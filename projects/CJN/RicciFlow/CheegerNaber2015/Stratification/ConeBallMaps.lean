/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.EffectiveConeSplitting

/-! Effective cone splitting from actual maps of closed balls at the two centers. -/

noncomputable section

open Set
open scoped NNReal

universe u v w

namespace Metric

/-- An actual map of the specified ambient-distance balls, with additive distortion, density
and center displacement all bounded by the same tolerance. -/
structure IsBasedBallApproximation {A X : Type*} [MetricSpace A] [MetricSpace X]
    {a : A} {p : X} {L : ℝ} (hL : 0 ≤ L)
    (F : closedBall a L → closedBall p L) (ε : ℝ) : Prop where
  center : dist (F ⟨a, mem_closedBall_self hL⟩).val p ≤ ε
  distortion : ∀ b c, |dist (F b) (F c) - dist b c| ≤ ε
  dense : ∀ y, ∃ x, dist (F x) y ≤ ε

/-- The normalized two-center cone-splitting principle, with the off-axis condition expressed
using the first given approximation and the second chart modeled on a pure metric cone. -/
theorem exists_coneSplitting_ballMap_tolerance (k : ℕ) (N : ℝ → ℕ) {L τ ψ : ℝ}
    (hL : 2 < L) (hτ : 0 < τ) (hψ : 0 < ψ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < ψ ∧
      ∀ (M : Type u) [MetricSpace M] [ProperSpace M] (p q : M),
      dist q p ≤ 1 → (∀ s > 0, HasBallNet p 3 s (N s)) →
      ∀ (A : Type v) [MetricSpace A] [CompactSpace A] (B : Type w) [MetricSpace B] [CompactSpace B]
      (F : closedBall (SplitCone.vertex : SplitCone k A) L → closedBall p L)
      (G : closedBall (EuclideanCone.vertex : EuclideanCone B) L → closedBall q L),
      IsBasedBallApproximation (by linarith : 0 ≤ L) F ε →
      IsBasedBallApproximation (by linarith : 0 ≤ L) G ε →
      (∀ a (ha : SplitCone.axis a ∈ closedBall (SplitCone.vertex : SplitCone k A) L),
        τ ≤ dist (F ⟨SplitCone.axis a, ha⟩).val q) → IsQuantitativelySymmetric (k + 1) ψ 1 p := by
  obtain ⟨δ, hδ, hδψ, H⟩ := exists_coneSplitting_tolerance.{u,v,w} k N hL (half_pos hτ) hψ
  let ε := min (δ / 3) (τ / 2)
  have hε : 0 < ε := lt_min (by positivity) (half_pos hτ)
  have he₁ : ε ≤ δ / 3 := min_le_left _ _
  have he₂ : ε ≤ τ / 2 := min_le_right _ _
  have hsmall : 3 * ε ≤ δ := by linarith
  refine ⟨ε, hε, by linarith, ?_⟩
  intro M mM cM p q hpq hnet A mA cA B mB cB F G hf hg hoff
  let U := BallCorrespondence.ofBallMap (by linarith : 0 ≤ L) hε.le F hf.center
    hf.distortion hf.dense
  let V := BallCorrespondence.ofBallMap (by linarith : 0 ≤ L) hε.le G hg.center
    hg.distortion hg.dense
  let W := V.symm.mapRight (SplitCone.zeroIsometry B).symm
  apply H M p q hpq hnet A B (U.weaken le_rfl hsmall) (W.weaken le_rfl hsmall)
  intro a y hy
  obtain ⟨ha, hnear⟩ := hy
  have hh := dist_triangle (F ⟨SplitCone.axis a, ha⟩).val y q
  linarith [hoff a ha]

end Metric
