/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.TwoCenterLimit

/-! Higher-rank cone limits from two marked centers and uniform unit-ball covering bounds. -/

noncomputable section

open Filter Set
open scoped Topology NNReal

namespace Metric

theorem ghDistClosedBalls_map_left {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    [ProperSpace X] [ProperSpace Y] [ProperSpace Z] (e : X ≃ᵢ Y) (x : X) (z : Z) (r : ℝ≥0) :
    ghDistClosedBalls (e x) z r = ghDistClosedBalls x z r := by
  rw [ghDistClosedBalls_comm (e x), ghDistClosedBalls_map_right, ghDistClosedBalls_comm]

namespace SplitCone

private theorem exists_split_subseq_nonempty {k : ℕ} {A B : ℕ → Type*}
    [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)] [∀ i, Nonempty (A i)]
    [∀ i, MetricSpace (B i)] [∀ i, CompactSpace (B i)] [∀ i, Nonempty (B i)]
    (x : ∀ i, SplitCone k (A i)) {D T τ : ℝ} (hD : 0 ≤ D) (hDT : D < T) (hτ : 0 < τ)
    (hx : ∀ i, dist (x i) vertex ≤ D) (hoff : ∀ i, τ ≤ (x i).snd.radius)
    (HA : UniformBallNets (fun i => (vertex : SplitCone k (A i))) 1)
    (HB : UniformBallNets (fun i => (vertex : SplitCone 0 (B i))) 1)
    {ε : ℕ → ℝ} (het : Tendsto ε atTop (𝓝 0))
    (C : ∀ i, BallCorrespondence (x i) (vertex : SplitCone 0 (B i)) T (ε i)) :
    ∃ (φ : ℕ → ℕ) (W : Type) (_ : MetricSpace W) (_ : CompactSpace W), StrictMono φ ∧
      TendstoPointedGromovHausdorff (fun i => SplitCone k (A (φ i))) (fun _ => vertex)
        (vertex : SplitCone (k + 1) W) ∧ ∀ R : ℝ≥0,
      Tendsto (fun i => ghDistClosedBalls (vertex : SplitCone k (A (φ i)))
        (vertex : SplitCone (k + 1) W) R) atTop (𝓝 0) := by
  obtain ⟨φ, Z, mZ, cZ, nZ, a, f, hφ, ha, hat, hGH, hfa, hfn⟩ :=
    exists_angular_approximations_subseq k A HA
  obtain ⟨ψ, W, mW, cW, _, b, g, hψ, hb, hbt, _, hgb, hgn⟩ :=
    exists_angular_approximations_subseq 0 (fun i => B (φ i)) (HB.comp hφ.tendsto_atTop)
  let σ := φ ∘ ψ
  have hσ : StrictMono σ := hφ.comp hψ
  let z i := angularLinkIsometry k (A (σ i)) (x (σ i))
  have hz (i : ℕ) : dist (z i) vertex ≤ D :=
    (angularLinkIsometry_dist_vertex _ _ _).trans_le (hx (σ i))
  have hzτ (i : ℕ) : τ ≤ (z i).snd.radius := (hoff (σ i)).trans_eq
    (angularLinkIsometry_radius _ _ _).symm
  let C' i : BallCorrespondence (z i) (vertex : SplitCone 0 (AngularLink (B (σ i)))) T (ε (σ i)) :=
    (((C (σ i)).mapRight (angularLinkIsometry 0 (B (σ i)))).symm.mapRight
      (angularLinkIsometry k (A (σ i)))).symm
  obtain ⟨L, cL, hp, hL⟩ := exists_pointed_split_limit_of_link_approximations z hD hDT hτ hz hzτ
    (fun i => f (ψ i)) g (fun i => ha (ψ i)) hb (fun i => hfa (ψ i)) (fun i => hfn (ψ i))
    hgb hgn (hat.comp hψ.tendsto_atTop) hbt (het.comp hσ.tendsto_atTop)
    (hGH.comp hψ.tendsto_atTop) C'
  refine ⟨σ, L, inferInstance, cL, hσ, hp.map_source_isometryEquiv
    (fun i => angularLinkIsometry k (A (σ i))) (fun _ => rfl), fun R => ?_⟩
  convert hL R using 1
  funext i
  exact (ghDistClosedBalls_map_left (angularLinkIsometry k (A (σ i))) vertex _ R).symm

/-- Off-axis marked points force nonempty original links. Vanishingly accurate cone balls
around them also force nonempty secondary links, because the old vertex is visible. -/
theorem exists_pointed_higher_split_subseq {k : ℕ} {A B : ℕ → Type*}
    [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, MetricSpace (B i)] [∀ i, CompactSpace (B i)]
    (x : ∀ i, SplitCone k (A i)) {D T τ : ℝ} (hD : 0 ≤ D) (hDT : D < T) (hτ : 0 < τ)
    (hx : ∀ i, dist (x i) vertex ≤ D) (hoff : ∀ i, τ ≤ (x i).snd.radius)
    (HA : UniformBallNets (fun i => (vertex : SplitCone k (A i))) 1)
    (HB : UniformBallNets (fun i => (vertex : SplitCone 0 (B i))) 1)
    {ε : ℕ → ℝ} (het : Tendsto ε atTop (𝓝 0))
    (C : ∀ i, BallCorrespondence (x i) (vertex : SplitCone 0 (B i)) T (ε i)) :
    ∃ (φ : ℕ → ℕ) (W : Type) (_ : MetricSpace W) (_ : CompactSpace W), StrictMono φ ∧
      TendstoPointedGromovHausdorff (fun i => SplitCone k (A (φ i))) (fun _ => vertex)
        (vertex : SplitCone (k + 1) W) ∧ ∀ R : ℝ≥0,
      Tendsto (fun i => ghDistClosedBalls (vertex : SplitCone k (A (φ i)))
        (vertex : SplitCone (k + 1) W) R) atTop (𝓝 0) := by
  have ha (i : ℕ) : Nonempty (A i) := by
    have hh := hτ.trans_le (hoff i)
    cases h : (x i).snd with
    | vertex => simp [h, EuclideanCone.radius] at hh
    | ray _ z => exact ⟨z⟩
  have hb : ∀ᶠ i in atTop, Nonempty (B i) := by
    filter_upwards [het.eventually_lt_const hτ] with i hei
    obtain ⟨w, hw⟩ := (C i).cover_left vertex (by
      rw [mem_closedBall, dist_comm]; exact (hx i).trans hDT.le)
    have hh := (abs_le.mp ((C i).distortion hw (C i).center)).2
    have hrad : (x i).snd.radius ≤ dist (x i) vertex :=
      (sq_le_sq₀ (EuclideanCone.radius_nonneg _) dist_nonneg).mp (by
        rw [dist_vertex_sq]; linarith [sq_nonneg ‖(x i).fst‖])
    have hdist : 0 < dist w vertex := by rw [dist_comm vertex (x i)] at hh; linarith [hoff i]
    have he : 0 < dist (zeroIsometry _ w) EuclideanCone.vertex :=
      ((zeroIsometry _).dist_eq w vertex).symm ▸ hdist
    rw [EuclideanCone.dist_vertex_right] at he
    cases h : zeroIsometry _ w with
    | vertex => simp [h, EuclideanCone.radius] at he
    | ray _ z => exact ⟨z⟩
  obtain ⟨φ, hφ, hB⟩ := extraction_of_frequently_atTop hb.frequently
  let : ∀ i, Nonempty (A (φ i)) := fun i => ha (φ i)
  let : ∀ i, Nonempty (B (φ i)) := hB
  obtain ⟨ψ, W, mW, cW, hψ, hh⟩ := exists_split_subseq_nonempty
    (B := fun i => B (φ i)) (fun i => x (φ i)) hD hDT hτ (fun i => hx (φ i))
    (fun i => hoff (φ i)) (HA.comp hφ.tendsto_atTop) (HB.comp hφ.tendsto_atTop)
    (het.comp hφ.tendsto_atTop) (fun i => C (φ i))
  exact ⟨φ ∘ ψ, W, mW, cW, hφ.comp hψ, hh⟩

/-- Closed observation balls converge to those of one higher-rank compact-link model. -/
theorem exists_higher_split_subseq_of_cone_ball_errors {k : ℕ} {A B : ℕ → Type*}
    [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, MetricSpace (B i)] [∀ i, CompactSpace (B i)]
    (x : ∀ i, SplitCone k (A i)) {D T τ : ℝ} (hD : 0 ≤ D) (hDT : D < T) (hτ : 0 < τ)
    (hx : ∀ i, dist (x i) vertex ≤ D) (hoff : ∀ i, τ ≤ (x i).snd.radius)
    (HA : UniformBallNets (fun i => (vertex : SplitCone k (A i))) 1)
    (HB : UniformBallNets (fun i => (vertex : SplitCone 0 (B i))) 1)
    {ε : ℕ → ℝ} (het : Tendsto ε atTop (𝓝 0))
    (C : ∀ i, BallCorrespondence (x i) (vertex : SplitCone 0 (B i)) T (ε i)) :
    ∃ (φ : ℕ → ℕ) (W : Type) (_ : MetricSpace W) (_ : CompactSpace W), StrictMono φ ∧
      ∀ R : ℝ≥0, Tendsto (fun i => ghDistClosedBalls (vertex : SplitCone k (A (φ i)))
        (vertex : SplitCone (k + 1) W) R) atTop (𝓝 0) := by
  obtain ⟨φ, W, mW, cW, hφ, _, h⟩ :=
    exists_pointed_higher_split_subseq x hD hDT hτ hx hoff HA HB het C
  exact ⟨φ, W, mW, cW, hφ, h⟩

end SplitCone
end Metric
