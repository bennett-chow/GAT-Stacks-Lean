/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.ProductBallCompactness
import RicciFlow.Geometry.Metric.EuclideanCone.ModelApproximations
import RicciFlow.Geometry.Metric.EuclideanCone.LocalProductRank

/-! Passing vanishing local product errors to a higher-rank cone model.
Finite-radius factor approximations retain their actual marked centers.
Their lifted correspondences combine with angular-link approximations to
construct an exact based product chart on a smaller limit cone ball. The
local rank theorem supplies a higher-rank cone based at the old vertex. -/

noncomputable section
open Set WithLp

namespace Metric.SplitCone
open Filter
open scoped Topology

/-- Vanishing cone-link and product-factor errors produce an exact based
product chart on every strictly smaller limit cone ball. -/
theorem exists_product_ball_of_link_and_factor_maps
    {k : ℕ} {A Y : ℕ → Type*} {Z W : Type*}
    [∀ i, MetricSpace (A i)] [∀ i, MetricSpace (Y i)]
    [MetricSpace Z] [CompactSpace Z] [MetricSpace W] [CompactSpace W]
    (y : ∀ i, Y i) (z : W) {r T : ℝ} (hr : 0 ≤ r) (hrT : r < T)
    (f : ∀ i, A i → Z) (g : ∀ i, closedBall (y i) T → W) {a b ε : ℕ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hfa : ∀ i x w, |dist (f i x) (f i w) - dist x w| ≤ a i)
    (hfn : ∀ i z, ∃ x, dist (f i x) z ≤ a i)
    (hgb : ∀ i x w, |dist (g i x) (g i w) - dist x w| ≤ b i)
    (hgn : ∀ i z, ∃ x, dist (g i x) z ≤ b i)
    (hat : Tendsto a atTop (𝓝 0)) (hbt : Tendsto b atTop (𝓝 0))
    (het : Tendsto ε atTop (𝓝 0))
    (hbase : Tendsto (fun i => g i ⟨y i, mem_closedBall_self (hr.trans hrT.le)⟩) atTop (𝓝 z))
    (C : ∀ i, BallCorrespondence (vertex : SplitCone k (A i))
      (toLp 2 ((0 : EuclideanSpace ℝ (Fin (k + 1))), y i)) T (ε i)) :
    ∃ e : closedBall (vertex : SplitCone k Z) r ≃ᵢ
        closedBall (toLp 2 ((0 : EuclideanSpace ℝ (Fin (k + 1))), z)) r,
      (e ⟨vertex, mem_closedBall_self hr⟩).val = toLp 2 (0, z) := by
  have hT : 0 ≤ T := hr.trans hrT.le
  let t := (T - r) / 3
  have ht : 0 < t := by dsimp [t]; linarith
  let α i := 3 * (T * a i)
  let d i := dist (g i ⟨y i, mem_closedBall_self hT⟩) z
  let β i := 3 * (b i + d i)
  have hα : Tendsto α atTop (𝓝 0) := by simpa [α] using (hat.const_mul T).const_mul 3
  have hd : Tendsto d atTop (𝓝 0) := by
    simpa only [d, dist_self] using hbase.dist (tendsto_const_nhds (x := z))
  have hβ : Tendsto β atTop (𝓝 0) := by simpa [β] using (hbt.add hd).const_mul 3
  have hsum : Tendsto (fun i => (α i + ε i) + β i) atTop (𝓝 0) := by
    simpa using (hα.add het).add hβ
  apply BallCorrespondence.exists_isometryEquiv_of_eventually hr hsum
  filter_upwards [hα.eventually_lt_const ht, het.eventually_lt_const ht,
    hβ.eventually_lt_const ht] with i h₁ h₂ h₃
  have heq : T = r + 3 * t := by dsimp [t]; ring
  let L := linkCorrespondence k (f i) (ha i) hT (hfa i) (hfn i)
  let P := BallCorrespondence.ofProductFactorApproximation
    (0 : EuclideanSpace ℝ (Fin (k + 1))) (y i) z hT le_rfl
    (add_nonneg (hb i) dist_nonneg) (g i)
    (fun x w => (hgb i x w).trans (le_add_of_nonneg_right dist_nonneg))
    (fun w => by
      obtain ⟨x, hx⟩ := hgn i w
      exact ⟨x, hx.trans (le_add_of_nonneg_right dist_nonneg)⟩)
    (le_add_of_nonneg_left (hb i))
  let J := L.symm.compOn (C i) (r := r + t) (by linarith) (by linarith)
    (by change r + t + α i ≤ T; linarith) (by linarith)
  exact ⟨J.compOn P (r := r) (by linarith) hrT.le
    (by change r + (α i + ε i) ≤ T; linarith)
    (by linarith)⟩

end Metric.SplitCone

namespace Metric.SplitCone
open Filter
open scoped Topology NNReal

/-- Vanishing local product errors on a sequence of cones force a subsequence
of every original observation ball to converge to a higher-rank cone. The
only uniform compactness inputs are actual nets on model and factor balls. -/
theorem exists_higher_model_subseq_of_product_errors
    {k : ℕ} {A Y : ℕ → Type*}
    [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, MetricSpace (Y i)] [∀ i, ProperSpace (Y i)] (y : ∀ i, Y i)
    (HA : UniformBallNets (fun i => (vertex : SplitCone k (A i))) 1)
    (HY : UniformBallNets y 2)
    {ε : ℕ → ℝ} (het : Tendsto ε atTop (𝓝 0))
    (C : ∀ i, BallCorrespondence (vertex : SplitCone k (A i))
      (toLp 2 ((0 : EuclideanSpace ℝ (Fin (k + 1))), y i)) 2 (ε i)) :
    ∃ (σ : ℕ → ℕ) (V : Type) (_ : MetricSpace V) (_ : CompactSpace V), StrictMono σ ∧
      ∀ R : ℝ≥0, Tendsto (fun i => ghDistClosedBalls (vertex : SplitCone k (A (σ i)))
        (vertex : SplitCone (k + 1) V) R) atTop (𝓝 0) := by
  obtain ⟨φ, Z, mZ, cZ, a, f, hφ, ha, hat, hfa, hfn, hGH⟩ :=
    exists_model_approximations_subseq HA
  obtain ⟨ψ, W, mW, cW, z, b, g, hψ, hb, hbt, hgb, hgn, hbase⟩ :=
    exists_closedBall_approximations_subseq (fun i => y (φ i)) (by norm_num : (0 : ℝ) ≤ 2)
      (HY.comp hφ.tendsto_atTop)
  let σ := φ ∘ ψ
  have hσ : StrictMono σ := hφ.comp hψ
  let C' (i : ℕ) : BallCorrespondence (vertex : SplitCone k (AngularLink (A (σ i))))
      (toLp 2 ((0 : EuclideanSpace ℝ (Fin (k + 1))), y (σ i))) 2 (ε (σ i)) :=
    ((C (σ i)).symm.mapRight (angularLinkIsometry k (A (σ i)))).symm
  obtain ⟨e, he⟩ := exists_product_ball_of_link_and_factor_maps
    (fun i => y (σ i)) z (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 2)
    (fun i => f (ψ i)) g (fun i => ha (ψ i)) hb (fun i => hfa (ψ i))
    (fun i => hfn (ψ i)) hgb hgn (hat.comp hψ.tendsto_atTop) hbt
    (het.comp hσ.tendsto_atTop) hbase C'
  obtain ⟨q, _, F, hF⟩ := exists_based_succ_cone_isometry_of_euclidean_product_ball
    (toLp 2 ((0 : EuclideanSpace ℝ (Fin (k + 1))), z)) (by norm_num : (0 : ℝ) < 1) e he
  refine ⟨σ, EuclideanCone.equator q.snd, inferInstance, inferInstance, hσ, fun R => ?_⟩
  have hc := (hGH R).comp hψ.tendsto_atTop
  simpa only [Function.comp_def, σ, ← hF, ghDistClosedBalls_map_right] using hc

end Metric.SplitCone
