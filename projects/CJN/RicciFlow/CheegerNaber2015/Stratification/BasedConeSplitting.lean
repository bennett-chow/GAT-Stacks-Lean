/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.OriginalBasedCenters

/-! Two-center improvement to an actual based higher-rank chart, suitable for iteration. -/

noncomputable section

open Set Filter
open scoped Topology NNReal

universe u v w

namespace Metric

/-- An off-axis second cone neighborhood forces higher symmetry at the old center.
The tolerance is uniform over spaces with the given radius-three net bounds. The new chart retains
the original center to within the prescribed error. -/
theorem exists_basedConeSplitting_tolerance (k : ℕ) (N : ℝ → ℕ) {L τ ψ : ℝ}
    (hL : 2 < L) (hτ : 0 < τ) (hψ : 0 < ψ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ψ ∧
      ∀ (M : Type u) [MetricSpace M] (p q : M),
      dist q p ≤ 1 → (∀ s > 0, HasBallNet p 3 s (N s)) →
      ∀ (A : Type v) [MetricSpace A] [CompactSpace A] (B : Type w) [MetricSpace B] [CompactSpace B]
      (F : BallCorrespondence (SplitCone.vertex : SplitCone k A) p L δ)
      (_ : BallCorrespondence q (SplitCone.vertex : SplitCone 0 B) L δ),
      (∀ a y, F.rel (SplitCone.axis a) y → τ ≤ dist y q) →
        HasBasedConeChart (k + 1) ψ 1 p := by
  classical
  by_contra! hbad
  let δ (i : ℕ) : ℝ := min (ψ / 2) (1 / ((i : ℝ) + 1))
  have hpos (i : ℕ) : 0 < δ i := lt_min (half_pos hψ) (by positivity)
  have hlt (i : ℕ) : δ i < ψ := (min_le_left _ _).trans_lt (half_lt_self hψ)
  have hδ : Tendsto δ atTop (𝓝 0) := squeeze_zero (fun i => (hpos i).le)
    (fun _ => min_le_right _ _) tendsto_one_div_add_atTop_nhds_zero_nat
  choose M mM p q hpq hnet A mA cA B mB cB F G hoff hfail using
    fun i => hbad (δ i) (hpos i) (hlt i)
  let : ∀ i, MetricSpace (M i) := mM
  let : ∀ i, MetricSpace (A i) := mA
  let : ∀ i, CompactSpace (A i) := cA
  let : ∀ i, MetricSpace (B i) := mB
  let : ∀ i, CompactSpace (B i) := cB
  have H : UniformBallNets p 3 := fun s hs => ⟨N s, Eventually.of_forall fun i => hnet i s hs⟩
  obtain ⟨φ, W, mW, cW, _, hc⟩ := SplitCone.exists_based_higher_model_on_original_unit_balls
    hL hτ hpq H hδ F G hoff
  obtain ⟨i, f, hf⟩ := (hc ψ hψ).exists
  exact hfail (φ i) (hasBasedConeChart_of_small_link (R := 1) (f := f) (by simpa using hf))

/-- The normalized two-center cone-splitting principle, with the off-axis condition expressed
using the first given approximation and the second chart modeled on a pure metric cone. -/
theorem exists_basedConeSplitting_ballMap_tolerance (k : ℕ) (N : ℝ → ℕ) {L τ ψ : ℝ}
    (hL : 2 < L) (hτ : 0 < τ) (hψ : 0 < ψ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < ψ ∧
      ∀ (M : Type u) [MetricSpace M] (p q : M),
      dist q p ≤ 1 → (∀ s > 0, HasBallNet p 3 s (N s)) →
      ∀ (A : Type v) [MetricSpace A] [CompactSpace A] (B : Type w) [MetricSpace B] [CompactSpace B]
      (F : closedBall (SplitCone.vertex : SplitCone k A) L → closedBall p L)
      (G : closedBall (EuclideanCone.vertex : EuclideanCone B) L → closedBall q L),
      IsBasedBallApproximation (by linarith : 0 ≤ L) F ε →
      IsBasedBallApproximation (by linarith : 0 ≤ L) G ε →
      (∀ a (ha : SplitCone.axis a ∈ closedBall (SplitCone.vertex : SplitCone k A) L),
        τ ≤ dist (F ⟨SplitCone.axis a, ha⟩).val q) → HasBasedConeChart (k + 1) ψ 1 p := by
  obtain ⟨δ, hδ, hδψ, H⟩ := exists_basedConeSplitting_tolerance.{u,v,w} k N hL (half_pos hτ) hψ
  let ε := min (δ / 3) (τ / 2)
  have hε : 0 < ε := lt_min (by positivity) (half_pos hτ)
  have he₁ : ε ≤ δ / 3 := min_le_left _ _
  have he₂ : ε ≤ τ / 2 := min_le_right _ _
  have hsmall : 3 * ε ≤ δ := by linarith
  refine ⟨ε, hε, by linarith, ?_⟩
  intro M mM p q hpq hnet A mA cA B mB cB F G hf hg hoff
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
