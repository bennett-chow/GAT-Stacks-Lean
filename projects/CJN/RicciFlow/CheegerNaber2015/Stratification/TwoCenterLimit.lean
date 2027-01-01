/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.EuclideanCone.VanishingErrors
import RicciFlow.Geometry.Metric.EuclideanCone.ModelPrecompactness
import RicciFlow.CheegerNaber2015.Stratification.ModelClosure
import RicciFlow.CheegerNaber2015.RicciLimits.TangentStrata

/-! Higher symmetry at the original tip of a sequence with two approximate cone structures. -/

noncomputable section

open Filter Set GromovHausdorff WithLp
open scoped Topology NNReal

namespace Metric.SplitCone

/-- Extract the moving off-axis tips in one compact ambient limit ball, apply local cone splitting,
and test every original observation ball against the same higher-rank compact-link model. -/
theorem exists_pointed_split_limit_of_link_approximations {k : ℕ} {A B : ℕ → Type*} {Z W : Type*}
    [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)] [∀ i, Nonempty (A i)]
    [∀ i, MetricSpace (B i)] [MetricSpace Z] [CompactSpace Z] [Nonempty Z]
    [MetricSpace W] [CompactSpace W] (x : ∀ i, SplitCone k (A i)) {D T τ : ℝ}
    (hD : 0 ≤ D) (hDT : D < T) (hτ : 0 < τ) (hx : ∀ i, dist (x i) vertex ≤ D)
    (hoff : ∀ i, τ ≤ (x i).snd.radius)
    (f : ∀ i, A i → Z) (g : ∀ i, B i → W) {a b ε : ℕ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hfa : ∀ i j l, |dist (f i j) (f i l) - dist j l| ≤ a i)
    (hfn : ∀ i z, ∃ j, dist (f i j) z ≤ a i)
    (hgb : ∀ i j l, |dist (g i j) (g i l) - dist j l| ≤ b i)
    (hgn : ∀ i z, ∃ j, dist (g i j) z ≤ b i)
    (hat : Tendsto a atTop (𝓝 0)) (hbt : Tendsto b atTop (𝓝 0)) (het : Tendsto ε atTop (𝓝 0))
    (hGH : Tendsto (fun i => ghDist (A i) Z) atTop (𝓝 0))
    (C : ∀ i, BallCorrespondence (x i) (vertex : SplitCone 0 (B i)) T (ε i)) :
    ∃ (S : Set Z) (_ : CompactSpace S),
      TendstoPointedGromovHausdorff (fun i => SplitCone k (A i)) (fun _ => vertex)
        (vertex : SplitCone (k + 1) S) ∧ ∀ R : ℝ≥0,
      Tendsto (fun i => ghDistClosedBalls (vertex : SplitCone k (A i))
        (vertex : SplitCone (k + 1) S) R) atTop (𝓝 0) := by
  let y i := mapLink (f i) (x i)
  have hy (i : ℕ) : y i ∈ closedBall vertex D := (dist_mapLink_vertex _ _).trans_le (hx i)
  obtain ⟨q, hq, φ, hφ, hconv⟩ := (isCompact_closedBall vertex D).tendsto_subseq hy
  have hrad : Tendsto (fun i => dist (y (φ i)).snd EuclideanCone.vertex) atTop
      (𝓝 (dist q.snd EuclideanCone.vertex)) :=
    (((WithLp.continuous_snd 2 _ _).tendsto q).comp hconv).dist tendsto_const_nhds
  have hpos : τ ≤ dist q.snd EuclideanCone.vertex := ge_of_tendsto hrad (Eventually.of_forall
    fun i => by simpa only [EuclideanCone.dist_vertex_right, y, mapLink, toLp_snd,
      EuclideanCone.radius_mapLink] using hoff (φ i))
  have hne : EuclideanCone.vertex ≠ q.snd := (dist_pos.mp (hτ.trans_le hpos)).symm
  let r := (D + T) / 2
  have hr : 0 ≤ r := by dsimp [r]; linarith
  have hqr : dist vertex q < r := by
    rw [dist_comm]; have hh : dist q vertex ≤ D := hq; dsimp [r]; linarith
  obtain ⟨e, he⟩ := exists_second_cone_ball_of_link_maps (fun i => x (φ i)) q hD hr
    (by dsimp [r]; linarith : r < T) (fun i => hx (φ i)) (fun i => f (φ i)) (fun i => g (φ i))
    (fun i => ha (φ i)) (fun i => hb (φ i)) (fun i => hfa (φ i)) (fun i => hfn (φ i))
    (fun i => hgb (φ i)) (fun i => hgn (φ i)) (hat.comp hφ.tendsto_atTop)
    (hbt.comp hφ.tendsto_atTop) (het.comp hφ.tendsto_atTop) hconv (fun i => C (φ i))
  let F := splitOfOverlappingConeBall q hne hqr e he
  have hF : F vertex = vertex := splitOfOverlappingConeBall_vertex q hne hqr e he
  have hbase := tendstoPointedGromovHausdorff_of_link_ghDist k A Z hGH
  have hp := hbase.map_target_isometryEquiv F.symm
  have htip : F.symm vertex = vertex := F.injective ((F.apply_symm_apply _).trans hF.symm)
  rw [htip] at hp
  refine ⟨EuclideanCone.equator q.snd, inferInstance, hp, fun R => ?_⟩
  have hzero : Tendsto (fun i => ghDistClosedBalls (vertex : SplitCone k (A i))
      (vertex : SplitCone k Z) R) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun _ => ghDistClosedBalls_vertex_le _ _ _ _)
      (by simpa using hGH.const_mul (R : ℝ))
  simpa only [← hF, ghDistClosedBalls_map_right] using hzero

/-- In particular every compact observation ball converges in GH distance. -/
theorem exists_split_limit_of_link_approximations {k : ℕ} {A B : ℕ → Type*} {Z W : Type*}
    [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)] [∀ i, Nonempty (A i)]
    [∀ i, MetricSpace (B i)] [MetricSpace Z] [CompactSpace Z] [Nonempty Z]
    [MetricSpace W] [CompactSpace W] (x : ∀ i, SplitCone k (A i)) {D T τ : ℝ}
    (hD : 0 ≤ D) (hDT : D < T) (hτ : 0 < τ) (hx : ∀ i, dist (x i) vertex ≤ D)
    (hoff : ∀ i, τ ≤ (x i).snd.radius)
    (f : ∀ i, A i → Z) (g : ∀ i, B i → W) {a b ε : ℕ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hfa : ∀ i j l, |dist (f i j) (f i l) - dist j l| ≤ a i)
    (hfn : ∀ i z, ∃ j, dist (f i j) z ≤ a i)
    (hgb : ∀ i j l, |dist (g i j) (g i l) - dist j l| ≤ b i)
    (hgn : ∀ i z, ∃ j, dist (g i j) z ≤ b i)
    (hat : Tendsto a atTop (𝓝 0)) (hbt : Tendsto b atTop (𝓝 0)) (het : Tendsto ε atTop (𝓝 0))
    (hGH : Tendsto (fun i => ghDist (A i) Z) atTop (𝓝 0))
    (C : ∀ i, BallCorrespondence (x i) (vertex : SplitCone 0 (B i)) T (ε i)) :
    ∃ (S : Set Z) (_ : CompactSpace S), ∀ R : ℝ≥0,
      Tendsto (fun i => ghDistClosedBalls (vertex : SplitCone k (A i))
        (vertex : SplitCone (k + 1) S) R) atTop (𝓝 0) := by
  obtain ⟨S, cS, _, h⟩ := exists_pointed_split_limit_of_link_approximations x hD hDT hτ hx hoff f g
    ha hb hfa hfn hgb hgn hat hbt het hGH C
  exact ⟨S, cS, h⟩

end Metric.SplitCone
