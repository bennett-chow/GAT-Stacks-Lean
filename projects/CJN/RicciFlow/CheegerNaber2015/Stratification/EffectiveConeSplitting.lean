/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.OriginalTwoCenters

/-! Uniform finite-error cone splitting at two marked centers on an original metric space. -/

noncomputable section

open Set Filter
open scoped Topology NNReal

universe u v w

namespace Metric

/-- An off-axis second cone neighborhood forces higher symmetry at the old center.
The tolerance is uniform over spaces with the given radius-three net bounds. The conclusion
uses the actual compact GH distance in (7.1), with observation radius normalized to one. -/
theorem exists_coneSplitting_tolerance (k : ℕ) (N : ℝ → ℕ) {L τ ψ : ℝ}
    (hL : 2 < L) (hτ : 0 < τ) (hψ : 0 < ψ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ψ ∧
      ∀ (M : Type u) [MetricSpace M] [ProperSpace M] (p q : M),
      dist q p ≤ 1 → (∀ s > 0, HasBallNet p 3 s (N s)) →
      ∀ (A : Type v) [MetricSpace A] [CompactSpace A] (B : Type w) [MetricSpace B] [CompactSpace B]
      (F : BallCorrespondence (SplitCone.vertex : SplitCone k A) p L δ)
      (_ : BallCorrespondence q (SplitCone.vertex : SplitCone 0 B) L δ),
      (∀ a y, F.rel (SplitCone.axis a) y → τ ≤ dist y q) →
        IsQuantitativelySymmetric (k + 1) ψ 1 p := by
  classical
  by_contra! hbad
  let δ (i : ℕ) : ℝ := min (ψ / 2) (1 / ((i : ℝ) + 1))
  have hpos (i : ℕ) : 0 < δ i := lt_min (half_pos hψ) (by positivity)
  have hlt (i : ℕ) : δ i < ψ := (min_le_left _ _).trans_lt (half_lt_self hψ)
  have hδ : Tendsto δ atTop (𝓝 0) := squeeze_zero (fun i => (hpos i).le)
    (fun _ => min_le_right _ _) tendsto_one_div_add_atTop_nhds_zero_nat
  choose M mM pM p q hpq hnet A mA cA B mB cB F G hoff hfail using
    fun i => hbad (δ i) (hpos i) (hlt i)
  let : ∀ i, MetricSpace (M i) := mM
  let : ∀ i, ProperSpace (M i) := pM
  let : ∀ i, MetricSpace (A i) := mA
  let : ∀ i, CompactSpace (A i) := cA
  let : ∀ i, MetricSpace (B i) := mB
  let : ∀ i, CompactSpace (B i) := cB
  have H : UniformBallNets p 3 := fun s hs => ⟨N s, Eventually.of_forall fun i => hnet i s hs⟩
  obtain ⟨φ, W, mW, cW, _, hc⟩ := SplitCone.exists_higher_model_on_original_unit_balls
    hL hτ hpq H hδ F G hoff
  obtain ⟨i, hi⟩ := (hc.eventually_lt_const hψ).exists
  apply hfail (φ i)
  let e := SplitCone.liftLinkIsometry.{u} (k + 1) W
  refine ⟨ULift.{u} W, inferInstance, inferInstance, ?_⟩
  change ghDistClosedBalls (p (φ i)) (e SplitCone.vertex) 1 < ψ * (1 : ℝ≥0)
  rw [ghDistClosedBalls_map_right, NNReal.coe_one, mul_one]
  exact hi

end Metric
