/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.FiniteGraphStep
import HarmonicMaps.Geometry.Reifenberg.SquashDisplacement
import HarmonicMaps.Geometry.AffineGraphCoordinates

/-!
# Uniform normal graphs for actual finite images

The seed-plane chart and the actual one-step graph transfer close induction
at every stage. All charts and the global displacement bound are derived
from the original family and the chosen cutoff budgets.
-/
open Set Metric EuclideanGeometry
open scoped NNReal ContDiff
noncomputable section

namespace Reifenberg.CutoffData
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (d : CutoffData c M₁ M₂) {k : ℕ} {δ : ℝ≥0}
  {L : E → ℝ → AffineSubspace ℝ E} (hF : IsReifenbergSubspaceFamily k δ c L)

private theorem finiteImage_zero_normal_graph (b : E) :
    let P := extendedPlane c L (partitionScale d.cutoff 0) b (2 * (1 / 1000 : ℝ) ^ 0)
    letI : NormedSpace ℝ P.direction := P.direction.normedSpace
    letI : NormedSpace ℝ P.directionᗮ := P.directionᗮ.normedSpace
    letI : Nonempty P := by
      dsimp only [P]
      rw [extendedPlane_eq_seed c L (partitionScale d.cutoff 0) b (by norm_num)]
      obtain ⟨z, hz, _⟩ := hF.seed_scale_properties.2.2.2
      exact ⟨⟨z, hz⟩⟩
    let u : P.direction → P.directionᗮ := fun _ => 0
    let F : P.direction → E := fun v => (orthogonalProjection P b : E) + (v : E) + (u v : E)
    ContDiff ℝ 2 u ∧
      F '' ball (0 : P.direction) 1 ⊆ d.finiteImage hF 0 ∧
      d.finiteImage hF 0 ∩ ball b (2 / 3 : ℝ) =
        F '' ball (0 : P.direction) 1 ∩ ball b (2 / 3 : ℝ) ∧
      ∀ v, u v = 0 ∧ fderiv ℝ u v = 0 ∧ fderiv ℝ (fderiv ℝ u) v = 0 := by
  let P := extendedPlane c L (partitionScale d.cutoff 0) b (2 * (1 / 1000 : ℝ) ^ 0)
  let : NormedSpace ℝ P.direction := P.direction.normedSpace
  let : NormedSpace ℝ P.directionᗮ := P.directionᗮ.normedSpace
  have hP : P = L 0 ((c 0 + 2) / 2) :=
    extendedPlane_eq_seed c L (partitionScale d.cutoff 0) b (by norm_num)
  let : Nonempty P := by
    rw [hP]
    obtain ⟨z, hz, _⟩ := hF.seed_scale_properties.2.2.2
    exact ⟨⟨z, hz⟩⟩
  let u : P.direction → P.directionᗮ := fun _ => 0
  let F : P.direction → E := fun v => (orthogonalProjection P b : E) + (v : E) + (u v : E)
  have hset : d.finiteImage hF 0 = (P : Set E) := by
    rw [d.finiteImage_zero hF, hP]
  have hinc : F '' ball (0 : P.direction) 1 ⊆ d.finiteImage hF 0 := by
    rintro z ⟨v, _hv, rfl⟩
    rw [hset]
    change (orthogonalProjection P b : E) + (v : E) + (0 : E) ∈ P
    rw [add_zero, add_comm]
    exact P.vadd_mem_of_mem_direction v.property (orthogonalProjection_mem b)
  change ContDiff ℝ 2 u ∧ F '' ball (0 : P.direction) 1 ⊆ d.finiteImage hF 0 ∧
    d.finiteImage hF 0 ∩ ball b (2 / 3 : ℝ) =
      F '' ball (0 : P.direction) 1 ∩ ball b (2 / 3 : ℝ) ∧
    ∀ v, u v = 0 ∧ fderiv ℝ u v = 0 ∧ fderiv ℝ (fderiv ℝ u) v = 0
  refine ⟨contDiff_const, hinc, ?_, ?_⟩
  · apply Subset.antisymm
    · rintro z ⟨hz, hzb⟩
      rw [hset] at hz
      let v : P.direction := ⟨z - (orthogonalProjection P b : E),
        P.vsub_mem_direction hz (orthogonalProjection_mem b)⟩
      have heq : F v = z := by
        change (orthogonalProjection P b : E) +
          (z - (orthogonalProjection P b : E)) + (0 : E) = z
        abel
      have hvnorm : ‖v‖ ≤ dist z b := by
        have h := P.norm_tangent_le_dist_graph_point b v (0 : P.directionᗮ)
        change ‖v‖ ≤ dist (F v) b at h
        rwa [heq] at h
      refine ⟨⟨v, ?_, heq⟩, hzb⟩
      rw [mem_ball, dist_zero_right]
      exact hvnorm.trans_lt ((show dist z b < (2 / 3 : ℝ) from hzb).trans (by norm_num))
    · exact inter_subset_inter_left _ hinc
  · intro v
    have hD : fderiv ℝ u = fun _ => 0 := by
      funext y
      exact fderiv_const_apply (0 : P.directionᗮ)
    refine ⟨rfl, ?_, ?_⟩
    · rw [hD]
    · rw [hD]
      exact fderiv_const_apply (0 : P.direction →L[ℝ] P.directionᗮ)

private theorem finiteImage_dist_squash_le_of_clipped_graphs (n : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (hcharts : ∀ a : ↥(d.centers n),
      let t := 2 * (1 / 1000 : ℝ) ^ n
      let P := extendedPlane c L (partitionScale d.cutoff n) a t
      letI : Nonempty P := hF.extendedPlane_nonempty (d.original_center hF n)
        (by positivity) (d.scale_eq_of_cutoff_eq_one n (d.center_core n a.property)).le
      ∃ u : P.direction → P.directionᗮ,
        (∀ v ∈ ball (0 : P.direction) (t / 2), ‖u v‖ ≤ A * (δ : ℝ) * t) ∧
        d.finiteImage hF n ∩ ball (a : E) (t / 3) =
          (fun v : P.direction => (orthogonalProjection P a : E) + (v : E) + (u v : E)) ''
            ball (0 : P.direction) (t / 2) ∩ ball (a : E) (t / 3)) :
    ∀ z ∈ d.finiteImage hF n,
      dist (d.squash hF n z) z ≤ A * (δ : ℝ) * (2 * (1 / 1000 : ℝ) ^ n) := by
  intro z hz
  apply d.dist_squash_le_of_local_infDist_le hF n (by positivity)
  intro a hza
  let t := 2 * (1 / 1000 : ℝ) ^ n
  let P := extendedPlane c L (partitionScale d.cutoff n) a t
  let : Nonempty P := hF.extendedPlane_nonempty (d.original_center hF n)
    (by dsimp [t]; positivity) (d.scale_eq_of_cutoff_eq_one n (d.center_core n a.property)).le
  obtain ⟨u, hheight, hclip⟩ := hcharts a
  have hgraph : z ∈
      (fun v : P.direction => (orthogonalProjection P a : E) + (v : E) + (u v : E)) ''
        ball (0 : P.direction) (t / 2) ∩ ball (a : E) (t / 3) := by
    rw [← hclip]
    exact ⟨hz, hza⟩
  obtain ⟨v, hv, rfl⟩ := hgraph.1
  rw [P.infDist_graph_point_eq_norm]
  exact hheight v hv

/-- Every actual finite image has uniform normal graphs at all admissible
centers. The coefficient depends only on the cutoff derivative budgets,
before the family, cutoffs, stage, and center are chosen. Full disk inclusion
and exact ambient clipping are both conclusions of the induction. -/
theorem finiteImage_exists_normal_graph
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000) (n : ℕ) {b : E}
    (hb : b ∈ ball (0 : E) 1) (hcb : c b ≤ 2 * (1 / 1000 : ℝ) ^ n) :
    let t := 2 * (1 / 1000 : ℝ) ^ n
    let P := extendedPlane c L (partitionScale d.cutoff n) b t
    letI : NormedSpace ℝ P.direction := P.direction.normedSpace
    letI : NormedSpace ℝ P.directionᗮ := P.directionᗮ.normedSpace
    letI : Nonempty P := hF.extendedPlane_nonempty (d.original_center hF n)
      (by positivity) (d.scale_eq_of_cutoff_eq_one n (d.cutoff_core n b hb hcb).eq_of_nhds).le
    let A := graphBound M₁ M₂
    ∃ u : P.direction → P.directionᗮ, ContDiffOn ℝ 2 u (ball 0 (t / 2)) ∧
      (fun y : P.direction => (orthogonalProjection P b : E) + (y : E) + (u y : E)) ''
        ball (0 : P.direction) (t / 2) ⊆ d.finiteImage hF n ∧
      d.finiteImage hF n ∩ ball b (t / 3) =
        (fun y : P.direction => (orthogonalProjection P b : E) + (y : E) + (u y : E)) ''
          ball (0 : P.direction) (t / 2) ∩ ball b (t / 3) ∧
      ∀ y ∈ ball (0 : P.direction) (t / 2),
        ‖u y‖ ≤ ((A * δ : ℝ≥0) : ℝ) * t ∧ ‖fderiv ℝ u y‖ ≤ (A * δ : ℝ≥0) ∧
          ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ ((A * δ : ℝ≥0) : ℝ) / t := by
  induction n generalizing b with
  | zero =>
    let P := extendedPlane c L (partitionScale d.cutoff 0) b (2 * (1 / 1000 : ℝ) ^ 0)
    let : NormedSpace ℝ P.direction := P.direction.normedSpace
    let : NormedSpace ℝ P.directionᗮ := P.directionᗮ.normedSpace
    obtain ⟨hu, hinc, hclip, _hzero⟩ := d.finiteImage_zero_normal_graph hF b
    dsimp only
    refine ⟨fun _ => 0, ?_, ?_, ?_, ?_⟩
    · exact hu.contDiffOn
    · simpa only [pow_zero, mul_one, show (2 : ℝ) / 2 = 1 by norm_num] using hinc
    · simpa only [pow_zero, mul_one, show (2 : ℝ) / 2 = 1 by norm_num] using hclip
    · intro y _hy
      refine ⟨?_, ?_, ?_⟩
      · rw [norm_zero]
        positivity
      · rw [(_hzero y).2.1, ContinuousLinearMap.opNorm_zero]
        positivity
      · rw [(_hzero y).2.2]
        change ‖(0 : P.direction →L[ℝ] P.direction →L[ℝ] P.directionᗮ)‖ ≤
          ((graphBound M₁ M₂ * δ : ℝ≥0) : ℝ) / (2 * (1 / 1000 : ℝ) ^ 0)
        rw [show ‖(0 : P.direction →L[ℝ] P.direction →L[ℝ] P.directionᗮ)‖ = 0 from
          ContinuousLinearMap.opNorm_zero]
        positivity
  | succ n ih =>
    have hparent : c b ≤ 2 * (1 / 1000 : ℝ) ^ n := by
      apply hcb.trans
      rw [pow_succ]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 1000) n]
    have hmove := d.finiteImage_dist_squash_le_of_clipped_graphs hF n
      (graphBound M₁ M₂ : ℝ) (graphBound M₁ M₂).coe_nonneg (by
        intro a
        obtain ⟨u, _hu, _hinc, hclip, hbounds⟩ :=
          ih (d.center_mem n a a.property).1 (d.center_mem n a a.property).2
        exact ⟨u, fun y hy => (hbounds y hy).1, hclip⟩)
    obtain ⟨u, hu, hinc, hclip, hbounds⟩ := ih hb hparent
    exact d.exists_finiteImage_succ_graph hF hsmall n hb hcb u hu
      (fun y hy => (hbounds y hy).1) (fun y hy => (hbounds y hy).2.1)
      (fun y hy => (hbounds y hy).2.2) hinc hclip hmove

/-- The uniform graph induction bounds the actual transition on the whole
finite image, including points outside the original unit ball. -/
theorem finiteImage_dist_squash_le
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000) (n : ℕ) :
    ∀ z ∈ d.finiteImage hF n,
      dist (d.squash hF n z) z ≤
        ((graphBound M₁ M₂ * δ : ℝ≥0) : ℝ) * (2 * (1 / 1000 : ℝ) ^ n) := by
  apply d.finiteImage_dist_squash_le_of_clipped_graphs hF n
    (graphBound M₁ M₂ : ℝ) (graphBound M₁ M₂).coe_nonneg
  intro a
  obtain ⟨u, _hu, _hinc, hclip, hbounds⟩ := d.finiteImage_exists_normal_graph hF hsmall n
    (d.center_mem n a a.property).1 (d.center_mem n a a.property).2
  exact ⟨u, fun y hy => (hbounds y hy).1, hclip⟩

/-- Every actual finite image has normal graphs whose height and two jets are
controlled by its local coherence error. The already-proved global parent
chart enters one full-coverage reset; no local-error induction is assumed. -/
theorem finiteImage_exists_normal_graph_with_coherence_bounds
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000) (n : ℕ) {b : E}
    (hb : b ∈ ball (0 : E) 1) (hcb : c b ≤ 2 * (1 / 1000 : ℝ) ^ n) :
    let t := 2 * (1 / 1000 : ℝ) ^ n
    let P := extendedPlane c L (partitionScale d.cutoff n) b t
    letI : NormedSpace ℝ P.direction := P.direction.normedSpace
    letI : NormedSpace ℝ P.directionᗮ := P.directionᗮ.normedSpace
    letI : Nonempty P := hF.extendedPlane_nonempty (d.original_center hF n)
      (by positivity) (d.scale_eq_of_cutoff_eq_one n (d.cutoff_core n b hb hcb).eq_of_nhds).le
    let C := localGraphBound M₁ M₂
    let e := (coherenceError (ball 0 1) c L b (2 * t) ((10 : ℝ) ^ 7)).toNNReal
    ∃ u : P.direction → P.directionᗮ, ContDiffOn ℝ 2 u (ball 0 (t / 2)) ∧
      (fun y : P.direction => (orthogonalProjection P b : E) + (y : E) + (u y : E)) ''
        ball (0 : P.direction) (t / 2) ⊆ d.finiteImage hF n ∧
      d.finiteImage hF n ∩ ball b (t / 3) =
        (fun y : P.direction => (orthogonalProjection P b : E) + (y : E) + (u y : E)) ''
          ball (0 : P.direction) (t / 2) ∩ ball b (t / 3) ∧
      ∀ y ∈ ball (0 : P.direction) (t / 2),
        ‖u y‖ ≤ ((C * e : ℝ≥0) : ℝ) * t ∧ ‖fderiv ℝ u y‖ ≤ (C * e : ℝ≥0) ∧
          ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ ((C * e : ℝ≥0) : ℝ) / t := by
  cases n with
  | zero =>
    let P := extendedPlane c L (partitionScale d.cutoff 0) b (2 * (1 / 1000 : ℝ) ^ 0)
    let : NormedSpace ℝ P.direction := P.direction.normedSpace
    let : NormedSpace ℝ P.directionᗮ := P.directionᗮ.normedSpace
    obtain ⟨hu, hinc, hclip, hzero⟩ := d.finiteImage_zero_normal_graph hF b
    dsimp only
    refine ⟨fun _ => 0, ?_, ?_, ?_, ?_⟩
    · exact hu.contDiffOn
    · simpa only [pow_zero, mul_one, show (2 : ℝ) / 2 = 1 by norm_num] using hinc
    · simpa only [pow_zero, mul_one, show (2 : ℝ) / 2 = 1 by norm_num] using hclip
    · intro y _hy
      refine ⟨?_, ?_, ?_⟩
      · rw [norm_zero]
        positivity
      · rw [(hzero y).2.1, ContinuousLinearMap.opNorm_zero]
        positivity
      · rw [(hzero y).2.2, ContinuousLinearMap.opNorm_zero]
        positivity
  | succ n =>
    have hparent : c b ≤ 2 * (1 / 1000 : ℝ) ^ n := by
      apply hcb.trans
      rw [pow_succ]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 1000) n]
    obtain ⟨u, hu, hinc, hclip, hbounds⟩ :=
      d.finiteImage_exists_normal_graph hF hsmall n hb hparent
    exact d.exists_finiteImage_succ_graph_with_coherence_bounds hF hsmall n hb hcb u hu
      (fun y hy => (hbounds y hy).1) (fun y hy => (hbounds y hy).2.1)
      (fun y hy => (hbounds y hy).2.2) hinc hclip (d.finiteImage_dist_squash_le hF hsmall n)

/-- Small coherence and a positive stopping scale give exact preservation of
the actual finite image on the smaller stopped ball. The displacement bound
is now derived from the uniform graph theorem rather than assumed. -/
theorem finiteImage_inter_ball_eq_of_scale_le
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000) {n m : ℕ} (hnm : n ≤ m)
    {x : E} (hx : x ∈ ball (0 : E) 1)
    (hscale : 2 * (1 / 1000 : ℝ) ^ n ≤ c x / 4) :
    d.finiteImage hF m ∩ ball x (c x / 40) =
      d.finiteImage hF n ∩ ball x (c x / 40) := by
  apply d.finiteImage_inter_ball_eq_of_displacement_le hF hnm hx hscale
  intro j hj z hz
  apply (d.finiteImage_dist_squash_le hF hsmall j z hz).trans
  have ht : 0 < 2 * (1 / 1000 : ℝ) ^ n := by positivity
  have hjn : 2 * (1 / 1000 : ℝ) ^ j ≤ 2 * (1 / 1000 : ℝ) ^ n :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
      (by norm_num : (0 : ℝ) ≤ 1 / 1000) (by norm_num : (1 / 1000 : ℝ) ≤ 1) hj)
      (by norm_num)
  have hAd : ((graphBound M₁ M₂ * δ : ℝ≥0) : ℝ) ≤ 1 / 100000 := by
    exact_mod_cast hsmall
  calc
    _ ≤ (1 / 100000 : ℝ) * (2 * (1 / 1000 : ℝ) ^ n) :=
      mul_le_mul hAd hjn (by positivity) (by norm_num)
    _ ≤ c x / 40 := by linarith

end Reifenberg.CutoffData
