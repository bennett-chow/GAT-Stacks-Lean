/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.FiniteGraphs

/-!
# Coarse separation and closed embeddings of the actual finite construction

Nearby source points at an active covering center lie inside one normal graph.
That nearby graph point also improves the affine origin offset, permitting
the stopped graph theorem on an entire smaller patch. Global displacement
controls far pairs. The resulting lower distance bound implies injectivity,
and properness promotes seed injectivity to a closed topological embedding.
-/
open Set Metric EuclideanGeometry
open scoped NNReal ContDiff
noncomputable section
namespace Reifenberg.CutoffData
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (d : CutoffData c M₁ M₂) {k : ℕ} {δ : ℝ≥0}
  {L : E → ℝ → AffineSubspace ℝ E} (hF : IsReifenbergSubspaceFamily k δ c L)

private theorem dist_le_two_mul_dist_squash_of_near_of_cutoff_ne_zero
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000) (n : ℕ) {z w : E}
    (hz : z ∈ d.finiteImage hF n) (hw : w ∈ d.finiteImage hF n)
    (hcut : d.cutoff n z ≠ 0)
    (hnear : dist z w < (2 * (1 / 1000 : ℝ) ^ n) / 100) :
    dist z w ≤ 2 * dist (d.squash hF n z) (d.squash hF n w) := by
  classical
  let t := 2 * (1 / 1000 : ℝ) ^ n
  let e : ℝ := (graphBound M₁ M₂ * δ : ℝ≥0)
  have ht : 0 < t := by dsimp [t]; positivity
  have he : e ≤ 1 / 100000 := by exact_mod_cast hsmall
  have he0 : 0 ≤ e := by dsimp [e]; positivity
  obtain ⟨a, ha, hwa⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show (∑ a ∈ d.centers n, d.weight n a z) ≠ 0 by rwa [d.sum_weight])
  have hza : dist z a ≤ 4 * (t / 1000) :=
    d.weight_support n a ha (subset_tsupport (d.weight n a) hwa)
  have hwaDist : dist w a < t / 100 + 4 * (t / 1000) := by
    have h := dist_triangle w z a
    rw [dist_comm w z] at h
    change dist z w < t / 100 at hnear
    linarith
  have hsmallt := mul_le_mul_of_nonneg_right he ht.le
  have hzball : z ∈ ball a (t / 3) := by change dist z a < t / 3; linarith
  have hwball : w ∈ ball a (t / 3) := by change dist w a < t / 3; linarith
  let P := extendedPlane c L (partitionScale d.cutoff n) a t
  let : NormedSpace ℝ P.direction := P.direction.normedSpace
  let : NormedSpace ℝ P.directionᗮ := P.directionᗮ.normedSpace
  let : Nonempty P := hF.extendedPlane_nonempty (d.original_center hF n) ht
    (d.scale_eq_of_cutoff_eq_one n (d.center_core n ha)).le
  obtain ⟨u, hu, _hinc, hclip, hbounds⟩ := d.finiteImage_exists_normal_graph hF hsmall n
    (d.center_mem n a ha).1 (d.center_mem n a ha).2
  let R : P.direction → E := fun y => (orthogonalProjection P a : E) + (y : E) + (u y : E)
  have hzin : z ∈ R '' ball (0 : P.direction) (t / 2) := by
    have h : z ∈ d.finiteImage hF n ∩ ball a (t / 3) := ⟨hz, hzball⟩
    rw [hclip] at h
    exact h.1
  have hwin : w ∈ R '' ball (0 : P.direction) (t / 2) := by
    have h : w ∈ d.finiteImage hF n ∩ ball a (t / 3) := ⟨hw, hwball⟩
    rw [hclip] at h
    exact h.1
  obtain ⟨y, hy, hyz⟩ := hzin
  obtain ⟨v, hv, hvw⟩ := hwin
  have hyn : ‖y‖ ≤ dist z a := by
    have h := P.norm_tangent_le_dist_graph_point a y (u y)
    change ‖y‖ ≤ dist (R y) a at h
    rwa [hyz] at h
  have hvn : ‖v‖ ≤ dist w a := by
    have h := P.norm_tangent_le_dist_graph_point a v (u v)
    change ‖v‖ ≤ dist (R v) a at h
    rwa [hvw] at h
  have hoffset : dist a (orthogonalProjection P a : E) ≤ 4 * (t / 1000) + e * t := by
    have h := P.dist_projection_le_dist_graph_point_add a (orthogonalProjection P a) y (u y)
    change dist a (orthogonalProjection P a : E) ≤ dist a (R y) + ‖u y‖ at h
    rw [hyz, dist_comm a z] at h
    have hb : ‖u y‖ ≤ e * t := (hbounds y hy).1
    linarith
  let U := ball (0 : P.direction) (t / 4)
  have hU : U ⊆ ball (0 : P.direction) (t / 2) := ball_subset_ball (by linarith)
  have hyU : y ∈ U := by change dist y 0 < t / 4; rw [dist_zero_right]; linarith
  have hvU : v ∈ U := by change dist v 0 < t / 4; rw [dist_zero_right]; linarith
  have hR (p : P.direction) (hp : p ∈ U) : R p ∈ ball a t := by
    have hpn : ‖p‖ < t / 4 := by simpa only [U, mem_ball, dist_zero_right] using hp
    have hb : ‖u p‖ ≤ e * t := (hbounds p (hU hp)).1
    have hnorm : ‖R p - (orthogonalProjection P a : E)‖ ≤ ‖p‖ + ‖u p‖ := by
      have heq' : R p - (orthogonalProjection P a : E) = (p : E) + (u p : E) := by
        dsimp [R]
        abel
      rw [heq']
      exact norm_add_le _ _
    have h := dist_triangle (R p) (orthogonalProjection P a : E) a
    rw [dist_eq_norm (R p) (orthogonalProjection P a : E),
      dist_comm (orthogonalProjection P a : E) a] at h
    change dist (R p) a < t
    linarith
  have hnum : (δ : ℝ) ≤ 1 / (2048 * (1 + 3 * (2000 * (M₁ : ℝ) + 4000000 * M₂))) := by
    apply (le_div_iff₀ (by positivity :
      0 < 2048 * (1 + 3 * (2000 * (M₁ : ℝ) + 4000000 * M₂)))).mpr
    dsimp [e, graphBound] at he
    norm_num only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_one] at he
    nlinarith [δ.coe_nonneg]
  obtain ⟨hδ, _hη, hκ, _hslope, _hcurv⟩ := squash_graph_smallness hF n
    (d.center_mem n a ha).1 (d.center_mem n a ha).2 hnum
  obtain ⟨_g, _hg, _hi, _hp, _hg1, _hg2, _hg0, _hH, hlip, _hmove, _hinj, _rest⟩ :=
    d.exists_squash_image_graph hF hδ n (d.center_mem n a ha).1 (d.center_mem n a ha).2
      (by apply NNReal.coe_lt_coe.mp; exact hκ.trans_lt (by norm_num))
      (orthogonalProjection P a) u U ∅ isOpen_ball (convex_ball _ _) (empty_subset U)
      (hu.mono hU)
      (fun p hp => ((hbounds p (hU hp)).2.1).trans (by change e ≤ 1; linarith))
      (by simp) hR (by simp)
  let H : P.direction → P.direction := fun p =>
    P.direction.orthogonalProjectionOnto (d.squash hF n (R p) - (orthogonalProjection P a : E))
  have hul : LipschitzOnWith (graphBound M₁ M₂ * δ) u U :=
    (convex_ball (0 : P.direction) (t / 4)).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun p hp => ((hu.mono hU).contDiffAt (isOpen_ball.mem_nhds hp)).differentiableAt
        (by norm_num))
      (fun p hp => NNReal.coe_le_coe.mp (hbounds p (hU hp)).2.1)
  have hsource : dist z w ≤ (1 + e) * dist y v := by
    have huLip : ‖u y - u v‖ ≤ e * ‖y - v‖ := hul.norm_sub_le hyU hvU
    calc
      dist z w = ‖((y : E) - (v : E)) + ((u y : E) - (u v : E))‖ := by
        rw [← hyz, ← hvw, dist_eq_norm]
        congr 1
        dsimp [R]
        abel
      _ ≤ ‖y - v‖ + ‖u y - u v‖ := norm_add_le _ _
      _ ≤ ‖y - v‖ + e * ‖y - v‖ := add_le_add_right huLip _
      _ = (1 + e) * dist y v := by rw [dist_eq_norm]; ring
  have herror : dist (H y - y) (H v - v) ≤ (1 / 8 : ℝ) * dist y v := by
    exact (hlip.dist_le_mul y hyU v hvU).trans (mul_le_mul_of_nonneg_right hκ dist_nonneg)
  have hcoord : dist y v ≤ dist (H y) (H v) + dist (H y - y) (H v - v) := by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
    calc
      ‖y - v‖ = ‖(H y - H v) - ((H y - y) - (H v - v))‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
  have hproj : dist (H y) (H v) ≤ dist (d.squash hF n z) (d.squash hF n w) := by
    rw [dist_eq_norm]
    change ‖P.direction.orthogonalProjectionOnto
      (d.squash hF n (R y) - (orthogonalProjection P a : E)) -
      P.direction.orthogonalProjectionOnto
        (d.squash hF n (R v) - (orthogonalProjection P a : E))‖ ≤ _
    rw [← map_sub, sub_sub_sub_cancel_right, hyz, hvw, dist_eq_norm]
    exact P.direction.norm_orthogonalProjectionOnto_apply_le _
  have hsourc' : dist z w ≤ (9 / 8 : ℝ) * dist y v :=
    hsource.trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
  nlinarith [dist_nonneg (x := y) (y := v)]

/-- A coarse lower distance bound holds on the whole actual finite image,
including mixed active and inactive pairs. -/
theorem dist_le_two_mul_dist_squash
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000) (n : ℕ)
    {z w : E} (hz : z ∈ d.finiteImage hF n) (hw : w ∈ d.finiteImage hF n) :
    dist z w ≤ 2 * dist (d.squash hF n z) (d.squash hF n w) := by
  let t := 2 * (1 / 1000 : ℝ) ^ n
  have ht : 0 < t := by dsimp [t]; positivity
  by_cases hfar : t / 100 ≤ dist z w
  · have hzmove := d.finiteImage_dist_squash_le hF hsmall n z hz
    have hwmove := d.finiteImage_dist_squash_le hF hsmall n w hw
    have he : ((graphBound M₁ M₂ * δ : ℝ≥0) : ℝ) ≤ 1 / 100000 := by
      exact_mod_cast hsmall
    have hsmallt := mul_le_mul_of_nonneg_right he ht.le
    have htriangle := dist_triangle4 z (d.squash hF n z) (d.squash hF n w) w
    rw [dist_comm z (d.squash hF n z)] at htriangle
    change dist (d.squash hF n z) z ≤ _ * t at hzmove
    change dist (d.squash hF n w) w ≤ _ * t at hwmove
    nlinarith
  · have hnear : dist z w < t / 100 := lt_of_not_ge hfar
    by_cases hcz : d.cutoff n z = 0
    · by_cases hcw : d.cutoff n w = 0
      · rw [d.squash_eq_self_of_cutoff_eq_zero hF n hcz,
          d.squash_eq_self_of_cutoff_eq_zero hF n hcw]
        linarith [dist_nonneg (x := z) (y := w)]
      · have h := d.dist_le_two_mul_dist_squash_of_near_of_cutoff_ne_zero hF hsmall n
          hw hz hcw (by rwa [dist_comm])
        simpa only [dist_comm] using h
    · exact d.dist_le_two_mul_dist_squash_of_near_of_cutoff_ne_zero hF hsmall n hz hw hcz hnear

/-- Every actual stopped transition is injective on its entire finite image.
The active-center charts also control collisions with inactive source points. -/
theorem squash_injOn_finiteImage
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000) (n : ℕ) :
    InjOn (d.squash hF n) (d.finiteImage hF n) := by
  intro z hz w hw heq
  have h := d.dist_le_two_mul_dist_squash hF hsmall n hz hw
  rw [heq, dist_self, mul_zero] at h
  exact dist_le_zero.mp h

/-- The actual finite composition is injective on the admissible seed plane. -/
theorem finiteMap_injOn_seed
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000) (n : ℕ) :
    InjOn (d.finiteMap hF n) (L 0 ((c 0 + 2) / 2) : Set E) := by
  induction n with
  | zero => intro z _hz w _hw heq; exact heq
  | succ n ih =>
    intro z hz w hw heq
    apply ih hz hw
    apply d.squash_injOn_finiteImage hF hsmall n
      (mem_image_of_mem (d.finiteMap hF n) hz) (mem_image_of_mem (d.finiteMap hF n) hw)
    exact heq

/-- The actual seed map is a closed topological embedding at every finite
stage. This conclusion uses properness in addition to injectivity. -/
theorem finiteMap_isClosedEmbedding_seed
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000) (n : ℕ) :
    Topology.IsClosedEmbedding
      (fun x : L 0 ((c 0 + 2) / 2) => d.finiteMap hF n x) := by
  have hseed : IsClosed (L 0 ((c 0 + 2) / 2) : Set E) :=
    (AffineSubspace.isClosed_direction_iff _).mp
      (L 0 ((c 0 + 2) / 2)).direction.closed_of_finiteDimensional
  have hproper := (d.finiteMap_isProperMap hF n).restrict hseed
  apply Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    hproper.continuous ?_ hproper.isClosedMap
  intro x y hxy
  exact Subtype.ext (d.finiteMap_injOn_seed hF hsmall n x.property y.property hxy)

end Reifenberg.CutoffData
