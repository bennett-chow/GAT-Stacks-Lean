/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.EuclideanCone.ProductLimit

/-! Uniform finite-error cone rank improvement on the original space.
A based cone comparison and a based Euclidean product comparison of one
higher rank force higher cone symmetry. The tolerance depends on the rank,
observation buffer, requested error, and radius-three covering bounds, and
is chosen before all original spaces and models. Constructing such product
comparisons from harmonic splitting maps remains a separate analytic step. -/

noncomputable section
open Set WithLp

namespace Metric.SplitCone
open Filter
open scoped Topology NNReal

/-- Simultaneous vanishing cone and higher-dimensional product errors force
higher cone symmetry in the limit of the original marked unit balls. -/
theorem exists_higher_model_on_original_unit_balls_of_product
    {k : ℕ} {A Y M : ℕ → Type*}
    [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, MetricSpace (Y i)] [∀ i, ProperSpace (Y i)]
    [∀ i, MetricSpace (M i)] [∀ i, ProperSpace (M i)]
    (p : ∀ i, M i) (y : ∀ i, Y i) {L : ℝ} (hL : 2 < L)
    (hm : UniformBallNets p 3) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (F : ∀ i, BallCorrespondence (vertex : SplitCone k (A i)) (p i) L (δ i))
    (G : ∀ i, BallCorrespondence (p i)
      (toLp 2 ((0 : EuclideanSpace ℝ (Fin (k + 1))), y i)) L (δ i)) :
    ∃ (φ : ℕ → ℕ) (W : Type) (_ : MetricSpace W) (_ : CompactSpace W), StrictMono φ ∧
      Tendsto (fun i => ghDistClosedBalls (p (φ i)) (vertex : SplitCone (k + 1) W) 1)
        atTop (𝓝 0) := by
  have HA : UniformBallNets (fun i => (vertex : SplitCone k (A i))) 1 :=
    UniformBallNets.of_correspondences _ p (by linarith) (by norm_num) hm hδ F
  have HP : UniformBallNets
      (fun i => toLp 2 ((0 : EuclideanSpace ℝ (Fin (k + 1))), y i)) 2 :=
    UniformBallNets.of_correspondences _ p hL.le (by norm_num) hm hδ (fun i => (G i).symm)
  have HY : UniformBallNets y 2 := HP.factor_snd _ y
  obtain ⟨σ, hσ, hs⟩ := extraction_of_frequently_atTop
    (hδ.eventually_lt_const (sub_pos.mpr hL)).frequently
  let C (i : ℕ) : BallCorrespondence (vertex : SplitCone k (A (σ i)))
      (toLp 2 ((0 : EuclideanSpace ℝ (Fin (k + 1))), y (σ i))) 2 (δ (σ i) + δ (σ i)) :=
    (F (σ i)).compOn (G (σ i)) hL.le hL.le (by linarith [hs i]) (by linarith [hs i])
  have hε : Tendsto (fun i => δ (σ i) + δ (σ i)) atTop (𝓝 0) := by
    simpa only [add_zero, Function.comp_def] using
      (hδ.comp hσ.tendsto_atTop).add (hδ.comp hσ.tendsto_atTop)
  obtain ⟨τ, W, mW, cW, hτ, hconv⟩ := exists_higher_model_subseq_of_product_errors
    (fun i => y (σ i)) (HA.comp hσ.tendsto_atTop) (HY.comp hσ.tendsto_atTop) hε C
  let φ := σ ∘ τ
  have hφ : StrictMono φ := hσ.comp hτ
  have hdist : Tendsto (fun i => ghDistClosedBalls (p (φ i)) (vertex : SplitCone k (A (φ i))) 1)
      atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
      (by simpa using ((hδ.comp hφ.tendsto_atTop).const_mul 13).div_const 2)
    filter_upwards [(hδ.comp hφ.tendsto_atTop).eventually_lt_const zero_lt_one] with i hi
    change δ (φ i) < 1 at hi
    change ghDistClosedBalls (p (φ i)) (vertex : SplitCone k (A (φ i))) 1 ≤ 13 * δ (φ i) / 2
    rw [ghDistClosedBalls_comm]
    exact (F (φ i)).ghDistClosedBalls_le 1 (by norm_num; linarith) (by simpa using hi.le)
      (by norm_num; linarith)
      (fun x => ⟨coneDilations.radialPath x, coneDilations.dist_radialPath x⟩)
  refine ⟨φ, W, mW, cW, hφ, squeeze_zero (fun _ => dist_nonneg)
    (fun i => ghDistClosedBalls_triangle (p (φ i)) (vertex : SplitCone k (A (φ i)))
      (vertex : SplitCone (k + 1) W) 1) ?_⟩
  simpa only [add_zero, φ, Function.comp_def] using hdist.add (hconv 1)

end Metric.SplitCone

namespace Metric
open Filter
open scoped Topology NNReal
universe u v w

/-- A cone comparison and a product comparison with one more Euclidean
direction force higher cone symmetry. The tolerance is uniform over all
models and original spaces with the prescribed radius-three net bounds.
Both comparisons are based local correspondences on radius L > 2. -/
theorem exists_coneProduct_tolerance (k : ℕ) (N : ℝ → ℕ) {L ψ : ℝ}
    (hL : 2 < L) (hψ : 0 < ψ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ψ ∧
      ∀ (M : Type u) [MetricSpace M] [ProperSpace M] (p : M),
      (∀ s > 0, HasBallNet p 3 s (N s)) →
      ∀ (A : Type v) [MetricSpace A] [CompactSpace A]
      (Y : Type w) [MetricSpace Y] [ProperSpace Y] (y : Y),
      BallCorrespondence (SplitCone.vertex : SplitCone k A) p L δ →
      BallCorrespondence p (toLp 2 ((0 : EuclideanSpace ℝ (Fin (k + 1))), y)) L δ →
        IsQuantitativelySymmetric (k + 1) ψ 1 p := by
  classical
  by_contra! hbad
  let δ (i : ℕ) : ℝ := min (ψ / 2) (1 / ((i : ℝ) + 1))
  have hpos (i : ℕ) : 0 < δ i := lt_min (half_pos hψ) (by positivity)
  have hlt (i : ℕ) : δ i < ψ := (min_le_left _ _).trans_lt (half_lt_self hψ)
  have hδ : Tendsto δ atTop (𝓝 0) := squeeze_zero (fun i => (hpos i).le)
    (fun _ => min_le_right _ _) tendsto_one_div_add_atTop_nhds_zero_nat
  choose M mM pM p hnet A mA cA Y mY pY y F G hfail using
    fun i => hbad (δ i) (hpos i) (hlt i)
  let : ∀ i, MetricSpace (M i) := mM
  let : ∀ i, ProperSpace (M i) := pM
  let : ∀ i, MetricSpace (A i) := mA
  let : ∀ i, CompactSpace (A i) := cA
  let : ∀ i, MetricSpace (Y i) := mY
  let : ∀ i, ProperSpace (Y i) := pY
  have H : UniformBallNets p 3 := fun s hs => ⟨N s, Eventually.of_forall fun i => hnet i s hs⟩
  obtain ⟨φ, W, mW, cW, _, hc⟩ := SplitCone.exists_higher_model_on_original_unit_balls_of_product
    p y hL H hδ F G
  obtain ⟨i, hi⟩ := (hc.eventually_lt_const hψ).exists
  apply hfail (φ i)
  let e := SplitCone.liftLinkIsometry.{u} (k + 1) W
  refine ⟨ULift.{u} W, inferInstance, inferInstance, ?_⟩
  change ghDistClosedBalls (p (φ i)) (e SplitCone.vertex) 1 < ψ * (1 : ℝ≥0)
  rw [ghDistClosedBalls_map_right, NNReal.coe_one, mul_one]
  exact hi

end Metric
