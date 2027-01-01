/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.PartitionData
import HarmonicMaps.Geometry.Reifenberg.ExtendedProjection
import HarmonicMaps.Geometry.Reifenberg.ExtendedIntersection

/-!
# Actual adjacent-stage planes at one admissible center

The two queries use the actual chosen cutoff scales. Exact choice consistency
permits their comparison at the child scale, so the affine-origin error is
proportional to that finer scale. The parent plane also stays within eleven
tenths of the child scale from the center, including across the seed branch.
-/
open Set Metric EuclideanGeometry
open scoped NNReal ENNReal
noncomputable section
namespace Reifenberg.CutoffData
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (d : CutoffData c M₁ M₂) {k : ℕ} {δ : ℝ≥0} {L : E → ℝ → AffineSubspace ℝ E}
  (hF : IsReifenbergSubspaceFamily k δ c L)

private theorem scale_eq_of_next_sublevel (n : ℕ) {b : E}
    (hb : b ∈ ball (0 : E) 1) (hcb : c b ≤ 2 * (1 / 1000 : ℝ) ^ (n + 1)) :
    partitionScale d.cutoff n b = 2 * (1 / 1000 : ℝ) ^ n := by
  apply d.scale_eq_of_cutoff_eq_one n
  apply (d.cutoff_core n b hb ?_).eq_of_nhds
  apply hcb.trans
  rw [pow_succ]
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 1000) n]

variable [FiniteDimensional ℝ E]

/-- The origins and direction projections of the actual adjacent planes
are controlled by the child-scale local coherence error, with the origin
bound measured at that finer scale.
No source-center, admissibility, coherence, or nonemptiness data are requested
from the caller beyond the original family and its chosen cutoffs. -/
theorem adjacent_plane_projection_bounds_coherence (hδ : (δ : ℝ) ≤ 1 / 16) (n : ℕ)
    {b : E} (hb : b ∈ ball (0 : E) 1)
    (hcb : c b ≤ 2 * (1 / 1000 : ℝ) ^ (n + 1)) :
    let t := 2 * (1 / 1000 : ℝ) ^ n
    let s := 2 * (1 / 1000 : ℝ) ^ (n + 1)
    let P := extendedPlane c L (partitionScale d.cutoff n) b t
    let Q := extendedPlane c L (partitionScale d.cutoff (n + 1)) b s
    letI : Nonempty P := hF.extendedPlane_nonempty (d.original_center hF n)
      (by positivity) (d.scale_eq_of_next_sublevel n hb hcb).le
    letI : Nonempty Q := hF.extendedPlane_nonempty (d.original_center hF (n + 1))
      (by positivity) (d.scale_eq_of_cutoff_eq_one (n + 1)
        (d.cutoff_core (n + 1) b hb hcb).eq_of_nhds).le
    let η := (coherenceError (ball 0 1) c L b (2 * s) ((10 : ℝ) ^ 7)).toReal
    ‖(orthogonalProjection P b : E) - (orthogonalProjection Q b : E)‖ ≤
      32 * η * s ∧
      ‖P.direction.starProjection - Q.direction.starProjection‖ ≤ 32 * η := by
  let t := 2 * (1 / 1000 : ℝ) ^ n
  let s := 2 * (1 / 1000 : ℝ) ^ (n + 1)
  have hs : 0 < s := by dsimp [s]; positivity
  have hts : t = 1000 * s := by dsimp [t, s]; rw [pow_succ]; ring
  have hσn : partitionScale d.cutoff n b ≤ t := (d.scale_eq_of_next_sublevel n hb hcb).le
  have hσs : partitionScale d.cutoff (n + 1) b ≤ s :=
    (d.scale_eq_of_cutoff_eq_one (n + 1) (d.cutoff_core (n + 1) b hb hcb).eq_of_nhds).le
  have hσt : partitionScale d.cutoff (n + 1) b ≤ t := hσs.trans (by linarith)
  have heq := extendedPlane_eq_of_admissible c L hσn hσt
  have h := hF.extendedProjection_bounds hδ (d.original_center hF (n + 1)) hb hs hσs
    (A := 10000) (by norm_num) (by norm_num) (mem_ball_self (by positivity)) hσt
    (by linarith : s / 10000 < t) (by linarith : t < 10000 * s) (mem_ball_self hs)
  dsimp only at h ⊢
  simpa only [← heq, t, s, show (1000 * 10000 : ℝ) = 10 ^ 7 by norm_num] using h

/-- The origins and direction projections of the actual adjacent planes
differ by at most `128 * δ`, with the origin bound measured at the child scale.
No source-center, admissibility, coherence, or nonemptiness data are requested
from the caller beyond the original family and its chosen cutoffs. -/
theorem adjacent_plane_projection_bounds (hδ : (δ : ℝ) ≤ 1 / 16) (n : ℕ)
    {b : E} (hb : b ∈ ball (0 : E) 1)
    (hcb : c b ≤ 2 * (1 / 1000 : ℝ) ^ (n + 1)) :
    let t := 2 * (1 / 1000 : ℝ) ^ n
    let s := 2 * (1 / 1000 : ℝ) ^ (n + 1)
    let P := extendedPlane c L (partitionScale d.cutoff n) b t
    let Q := extendedPlane c L (partitionScale d.cutoff (n + 1)) b s
    letI : Nonempty P := hF.extendedPlane_nonempty (d.original_center hF n)
      (by positivity) (d.scale_eq_of_next_sublevel n hb hcb).le
    letI : Nonempty Q := hF.extendedPlane_nonempty (d.original_center hF (n + 1))
      (by positivity) (d.scale_eq_of_cutoff_eq_one (n + 1)
        (d.cutoff_core (n + 1) b hb hcb).eq_of_nhds).le
    ‖(orthogonalProjection P b : E) - (orthogonalProjection Q b : E)‖ ≤
      128 * (δ : ℝ) * s ∧
      ‖P.direction.starProjection - Q.direction.starProjection‖ ≤ 128 * (δ : ℝ) := by
  let s := 2 * (1 / 1000 : ℝ) ^ (n + 1)
  have hs : 0 < s := by dsimp [s]; positivity
  have h := d.adjacent_plane_projection_bounds_coherence hF hδ n hb hcb
  have hη : (coherenceError (ball 0 1) c L b (2 * s) ((10 : ℝ) ^ 7)).toReal ≤
      4 * (δ : ℝ) := by
    have he := hF.coherenceError_le (by linarith) hb (by positivity : 0 < 2 * s)
      (by change c b ≤ s at hcb; linarith : c b ≤ 2 * s)
      (by norm_num : (10 : ℝ) ≤ 10 ^ 7) (by norm_num : (10 : ℝ) ^ 7 ≤ 10 ^ 13)
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
    rwa [ENNReal.toReal_ofReal (by positivity : 0 ≤ 4 * (δ : ℝ))] at hr
  dsimp only [s] at hη hs
  dsimp only at h ⊢
  constructor
  · apply h.1.trans
    nlinarith [mul_le_mul_of_nonneg_right hη hs.le]
  · apply h.2.trans
    linarith

/-- At a child-admissible center the actual parent plane is less than eleven
tenths of the child scale away. This is an offset estimate, not membership. -/
theorem parent_plane_offset_lt (hδ : (δ : ℝ) ≤ 1 / 16) (n : ℕ)
    {b : E} (hb : b ∈ ball (0 : E) 1)
    (hcb : c b ≤ 2 * (1 / 1000 : ℝ) ^ (n + 1)) :
    let t := 2 * (1 / 1000 : ℝ) ^ n
    let s := 2 * (1 / 1000 : ℝ) ^ (n + 1)
    let P := extendedPlane c L (partitionScale d.cutoff n) b t
    letI : Nonempty P := hF.extendedPlane_nonempty (d.original_center hF n)
      (by positivity) (d.scale_eq_of_next_sublevel n hb hcb).le
    dist b (orthogonalProjection P b : E) < (11 / 10 : ℝ) * s := by
  let t := 2 * (1 / 1000 : ℝ) ^ n
  let s := 2 * (1 / 1000 : ℝ) ^ (n + 1)
  have hs : 0 < s := by dsimp [s]; positivity
  have hts : t = 1000 * s := by dsimp [t, s]; rw [pow_succ]; ring
  have hs2 : s ≤ 2 := by
    dsimp only [s]
    have hp : (1 / 1000 : ℝ) ^ (n + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  obtain ⟨z, hz, hzb⟩ := hF.extendedPlane_intersects_near_cutoff
    (d.original_center hF n) hb hs hcb hs2 (by linarith : s ≤ t) hts.le
    (d.scale_eq_of_next_sublevel n hb hcb).le
  dsimp only
  rw [dist_orthogonalProjection_eq_infDist]
  apply (infDist_le_dist_of_mem hz).trans_lt
  have hd : dist b z < ((101 / 100 : ℝ) + (δ : ℝ)) * s := by
    simpa only [mem_ball, dist_comm] using hzb
  have he : ((101 / 100 : ℝ) + (δ : ℝ)) * s ≤ (11 / 10 : ℝ) * s := by
    nlinarith
  exact hd.trans_le he

end Reifenberg.CutoffData
