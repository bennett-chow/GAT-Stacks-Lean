/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.OffAxisWitness

/-! Two approximate cone neighborhoods on the original spaces improve their symmetry. -/

noncomputable section

open Set Filter
open scoped Topology NNReal

namespace Metric

/-- The fixed ambient radius-three nets control the unit balls of nearby model charts. -/
theorem UniformBallNets.models_of_correspondences {M A : ℕ → Type*} [∀ i, MetricSpace (M i)]
    [∀ i, MetricSpace (A i)] {p q : ∀ i, M i} {o : ∀ i, A i} {L : ℝ} (hL : 1 ≤ L)
    (hpq : ∀ i, dist (q i) (p i) ≤ 1) (hm : UniformBallNets p 3)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) (C : ∀ i, BallCorrespondence (o i) (q i) L (δ i)) :
    UniformBallNets o 1 := by
  intro s hs
  obtain ⟨N, hN⟩ := hm (s / 4) (by positivity)
  refine ⟨N, ?_⟩
  filter_upwards [hN, hδ.eventually_lt_const (by positivity : 0 < s / 2),
    hδ.eventually_lt_const zero_lt_one] with i hi hδs hδ₁
  obtain ⟨t, ht, hall⟩ := (C i).hasBallNet hL (by linarith [hpq i]) hi
  refine ⟨t, ht, fun z => ?_⟩
  obtain ⟨w, hw, hd⟩ := hall z
  exact ⟨w, hw, hd.trans_le (by linarith)⟩

namespace SplitCone

/-- A sequence of two centered local cone comparisons with vanishing errors and a fixed off-axis
separation has a higher-rank model approximating its original marked unit balls.
A covering bound for the actual radius-three balls is the sole compactness assumption. -/
theorem exists_pointed_higher_model_from_two_centers {k : ℕ} {A B M : ℕ → Type*}
    [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, MetricSpace (B i)] [∀ i, CompactSpace (B i)]
    [∀ i, MetricSpace (M i)] {p q : ∀ i, M i} {L τ : ℝ}
    (hL : 2 < L) (hτ : 0 < τ) (hpq : ∀ i, dist (q i) (p i) ≤ 1) (hm : UniformBallNets p 3)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (F : ∀ i, BallCorrespondence (vertex : SplitCone k (A i)) (p i) L (δ i))
    (G : ∀ i, BallCorrespondence (q i) (vertex : SplitCone 0 (B i)) L (δ i))
    (hoff : ∀ i a y, (F i).rel (axis a) y → τ ≤ dist y (q i)) :
    ∃ (φ : ℕ → ℕ) (W : Type) (_ : MetricSpace W) (_ : CompactSpace W), StrictMono φ ∧
      TendstoPointedGromovHausdorff (fun i => SplitCone k (A (φ i))) (fun _ => vertex)
        (vertex : SplitCone (k + 1) W) ∧ ∀ R : ℝ≥0,
        Tendsto (fun i => ghDistClosedBalls (vertex : SplitCone k (A (φ i)))
          (vertex : SplitCone (k + 1) W) R) atTop (𝓝 0) := by
  let t := (L - 2) / 8
  have ht : 0 < t := by dsimp [t]; linarith
  have he := (hδ.eventually_lt_const ht).and (hδ.eventually_lt_const (half_pos hτ))
  obtain ⟨φ, hφ, hsmall⟩ := extraction_of_frequently_atTop he.frequently
  choose z hz hr hC using fun i => exists_offAxis_model_witness hL (hpq (φ i))
    (hsmall i).1.le (hsmall i).2.le (F (φ i)) (G (φ i)) (hoff (φ i))
  have hA := hm.models_of_correspondences (by linarith : 1 ≤ L) (q := p)
    (fun i => (dist_self _).le.trans zero_le_one) hδ F
  have hB := hm.models_of_correspondences (by linarith : 1 ≤ L) hpq hδ (fun i => (G i).symm)
  have hδφ : Tendsto (fun i => 2 * δ (φ i)) atTop (𝓝 0) := by
    simpa using (hδ.comp hφ.tendsto_atTop).const_mul 2
  obtain ⟨ψ, W, mW, cW, hψ, hconv⟩ := exists_pointed_higher_split_subseq z
    (by dsimp [t] at ht; linarith : 0 ≤ 1 + (L - 2) / 8)
    (by linarith : 1 + (L - 2) / 8 < 1 + 4 * ((L - 2) / 8)) (half_pos hτ) hz hr
    (hA.comp hφ.tendsto_atTop) (hB.comp hφ.tendsto_atTop) hδφ (fun i => (hC i).some)
  let σ := φ ∘ ψ
  have hσ : StrictMono σ := hφ.comp hψ
  exact ⟨σ, W, mW, cW, hσ, hconv⟩

/-- A sequence of two centered local cone comparisons with vanishing errors and a fixed off-axis
separation has a higher-rank model approximating its original marked unit balls.
A covering bound for the actual radius-three balls is the sole compactness assumption. -/
theorem exists_higher_model_on_original_unit_balls {k : ℕ} {A B M : ℕ → Type*}
    [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, MetricSpace (B i)] [∀ i, CompactSpace (B i)]
    [∀ i, MetricSpace (M i)] [∀ i, ProperSpace (M i)] {p q : ∀ i, M i} {L τ : ℝ}
    (hL : 2 < L) (hτ : 0 < τ) (hpq : ∀ i, dist (q i) (p i) ≤ 1) (hm : UniformBallNets p 3)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (F : ∀ i, BallCorrespondence (vertex : SplitCone k (A i)) (p i) L (δ i))
    (G : ∀ i, BallCorrespondence (q i) (vertex : SplitCone 0 (B i)) L (δ i))
    (hoff : ∀ i a y, (F i).rel (axis a) y → τ ≤ dist y (q i)) :
    ∃ (φ : ℕ → ℕ) (W : Type) (_ : MetricSpace W) (_ : CompactSpace W), StrictMono φ ∧
      Tendsto (fun i => ghDistClosedBalls (p (φ i)) (vertex : SplitCone (k + 1) W) 1)
        atTop (𝓝 0) := by
  obtain ⟨σ, W, mW, cW, hσ, _, hconv⟩ := exists_pointed_higher_model_from_two_centers
    hL hτ hpq hm hδ F G hoff
  have hdist : Tendsto (fun i => ghDistClosedBalls (p (σ i)) (vertex : SplitCone k (A (σ i))) 1)
      atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
      (by simpa using ((hδ.comp hσ.tendsto_atTop).const_mul 13).div_const 2)
    filter_upwards [(hδ.comp hσ.tendsto_atTop).eventually_lt_const zero_lt_one] with i hi
    change δ (σ i) < 1 at hi
    change ghDistClosedBalls (p (σ i)) (vertex : SplitCone k (A (σ i))) 1 ≤ 13 * δ (σ i) / 2
    rw [ghDistClosedBalls_comm]
    exact (F (σ i)).ghDistClosedBalls_le 1 (by norm_num; linarith) (by simpa using hi.le)
      (by norm_num; linarith)
      (fun x => ⟨coneDilations.radialPath x, coneDilations.dist_radialPath x⟩)
  refine ⟨σ, W, mW, cW, hσ, squeeze_zero (fun _ => dist_nonneg)
    (fun i => ghDistClosedBalls_triangle (p (σ i)) (vertex : SplitCone k (A (σ i)))
      (vertex : SplitCone (k + 1) W) 1) ?_⟩
  simpa only [add_zero] using hdist.add (hconv 1)

end SplitCone
end Metric
