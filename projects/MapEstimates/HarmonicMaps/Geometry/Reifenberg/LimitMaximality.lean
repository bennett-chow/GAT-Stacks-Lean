/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.LimitMap
import HarmonicMaps.Geometry.Reifenberg.ExtendedIntersection

import HarmonicMaps.Geometry.Reifenberg.CutoffTruncation

/-!
# Sharp maximality of the actual limit image

At any positive radius above the stopping cutoff, choose the last coarser
construction stage. The finer-scale intersection estimate places its reference
plane close to the center. Full finite-graph inclusion provides a point of the
actual finite image, and the uniform tail moves it into the actual limit image.
Closedness then includes every center with zero stopping cutoff.

This proves the maximality conclusion of Chapter 6,
`t:reifenberg_subspace_structure` (2), for the actual stopped construction.
-/
open Set Metric EuclideanGeometry
open scoped NNReal
noncomputable section
namespace Reifenberg.CutoffData
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (d : CutoffData c M₁ M₂) {k : ℕ} {δ : ℝ≥0}
  {L : E → ℝ → AffineSubspace ℝ E} (hF : IsReifenbergSubspaceFamily k δ c L)

private theorem range_limitMap_inter_ball_two_mul_nonempty_of_le_two
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000)
    {x : E} {r : ℝ} (hx : x ∈ ball (0 : E) 1) (hr : 0 < r)
    (hcr : c x ≤ r) (hr2 : r ≤ 2) :
    (range (d.limitMap hF) ∩ ball x (2 * r)).Nonempty := by
  obtain ⟨n, hnlo, hnhi⟩ := exists_nat_pow_near_of_lt_one
    (by positivity : 0 < r / 2) (by linarith : r / 2 ≤ 1)
    (by norm_num : (0 : ℝ) < 1 / 1000) (by norm_num : (1 / 1000 : ℝ) < 1)
  let t := 2 * (1 / 1000 : ℝ) ^ n
  have ht : 0 < t := by dsimp [t]; positivity
  have hrt : r ≤ t := by dsimp only [t]; linarith
  have htr : t ≤ 1000 * r := by
    rw [pow_succ] at hnlo
    dsimp only [t]
    linarith
  have hct : c x ≤ t := hcr.trans hrt
  have hscale : partitionScale d.cutoff n x = t :=
    d.scale_eq_of_cutoff_eq_one n (d.cutoff_core n x hx hct).eq_of_nhds
  let P := extendedPlane c L (partitionScale d.cutoff n) x t
  let : NormedSpace ℝ P.direction := P.direction.normedSpace
  let : NormedSpace ℝ P.directionᗮ := P.directionᗮ.normedSpace
  let : Nonempty P := hF.extendedPlane_nonempty (d.original_center hF n) ht hscale.le
  let a : E := orthogonalProjection P x
  have hoff : dist x a < ((101 / 100 : ℝ) + (δ : ℝ)) * r := by
    obtain ⟨p, hp, hpx⟩ := hF.extendedPlane_intersects_near_cutoff
      (d.original_center hF n) hx hr hcr hr2 hrt htr hscale.le
    dsimp only [a]
    rw [dist_orthogonalProjection_eq_infDist]
    apply (infDist_le_dist_of_mem hp).trans_lt
    simpa only [mem_ball, dist_comm] using hpx
  obtain ⟨u, _hu, hinc, _hclip, hbounds⟩ :=
    d.finiteImage_exists_normal_graph hF hsmall n hx hct
  have hzero : (0 : P.direction) ∈ ball (0 : P.direction) (t / 2) :=
    mem_ball_self (by positivity)
  let z : E := a + (u 0 : E)
  have hz : z ∈ d.finiteImage hF n := by
    apply hinc
    refine ⟨0, hzero, ?_⟩
    simp only [ZeroMemClass.coe_zero, add_zero]
    rfl
  let e : ℝ := (graphBound M₁ M₂ * δ : ℝ≥0)
  have he : e ≤ 1 / 100000 := by exact_mod_cast hsmall
  have hA : (1 : ℝ≥0) ≤ graphBound M₁ M₂ := by
    unfold graphBound
    calc
      1 ≤ (256000 : ℝ≥0) + 2 * 128 := by norm_num
      _ ≤ _ := le_add_of_nonneg_right zero_le
  have hδe : (δ : ℝ) ≤ e := by
    exact_mod_cast (show δ ≤ graphBound M₁ M₂ * δ by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hA (show 0 ≤ δ from zero_le))
  have hza : dist z a ≤ e * t := by
    simpa only [z, dist_eq_norm, add_sub_cancel_left, Submodule.norm_coe] using
      (hbounds 0 hzero).1
  obtain ⟨b, hb, hbn⟩ := hz
  let b₀ : L 0 ((c 0 + 2) / 2) := ⟨b, hb⟩
  have htail : dist (d.limitMap hF b₀) z ≤ e * t / (1 - (1 / 1000 : ℝ)) := by
    rw [dist_comm, ← hbn]
    convert d.dist_finiteMap_limitMap_le hF hsmall n b₀ using 1
    dsimp [e, t, b₀]
    ring
  have het : e * t ≤ r / 100 := by
    calc
      _ ≤ (1 / 100000 : ℝ) * (1000 * r) :=
        mul_le_mul he htr ht.le (by norm_num)
      _ = _ := by ring
  have htail' : dist (d.limitMap hF b₀) z ≤ r / 100 / (1 - (1 / 1000 : ℝ)) :=
    htail.trans (div_le_div_of_nonneg_right het (by norm_num))
  refine ⟨d.limitMap hF b₀, mem_range_self b₀, ?_⟩
  change dist (d.limitMap hF b₀) x < 2 * r
  have htriangle := (dist_triangle (d.limitMap hF b₀) z x).trans
    (add_le_add le_rfl (dist_triangle z a x))
  rw [dist_comm a x] at htriangle
  have hδr : (δ : ℝ) * r ≤ (1 / 100000 : ℝ) * r :=
    mul_le_mul_of_nonneg_right (hδe.trans he) hr.le
  have hza' := hza.trans het
  norm_num at htail'
  nlinarith

/-- At every positive radius above the original stopping cutoff, the actual
limit image meets the open ball of twice that radius. In particular this keeps
the sharp factor two at positive stopping scale. -/
theorem range_limitMap_inter_ball_two_mul_nonempty
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000)
    {x : E} {r : ℝ} (hx : x ∈ ball (0 : E) 1) (hr : 0 < r) (hcr : c x ≤ r) :
    (range (d.limitMap hF) ∩ ball x (2 * r)).Nonempty := by
  by_cases hr2 : r ≤ 2
  · exact d.range_limitMap_inter_ball_two_mul_nonempty_of_le_two hF hsmall hx hr hcr hr2
  · obtain ⟨y, hy, hyb⟩ := d.range_limitMap_inter_ball_two_mul_nonempty_of_le_two
      hF hsmall hx (by norm_num : (0 : ℝ) < 2) (hF.cutoff_bounds x hx).2.le le_rfl
    exact ⟨y, hy, ball_subset_ball (by linarith : 2 * (2 : ℝ) ≤ 2 * r) hyb⟩

/-- Every admissible center with zero stopping cutoff belongs to the actual
limit image. This uses closedness and the arbitrarily small positive-radius
intersection statement, without interpreting the empty radius-zero ball. -/
theorem mem_range_limitMap_of_cutoff_eq_zero
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000)
    {x : E} (hx : x ∈ ball (0 : E) 1) (hc : c x = 0) :
    x ∈ range (d.limitMap hF) := by
  apply (Metric.mem_of_closed' (d.limitMap_isClosedEmbedding hF hsmall).isClosed_range).mpr
  intro ε hε
  obtain ⟨y, hy, hyb⟩ := d.range_limitMap_inter_ball_two_mul_nonempty hF hsmall hx
    (by positivity : 0 < ε / 2) (by rw [hc]; positivity)
  refine ⟨y, hy, ?_⟩
  have heps : 2 * (ε / 2) = ε := by ring
  simpa only [mem_ball, dist_comm, heps] using hyb

end Reifenberg.CutoffData

/-!
# Interior sampling centers on the actual limit and canonical finite prefix

Source: working v89, Chapter6, `l:reifenberg:actual_carrier_clipped_comparison`.
Maximality produces the point on the same carrier.
The local cutoff estimate is used only after both points are inside B1.
No measure, spatial-fit, Dini or upper-mass hypothesis is used.
-/

open Set Metric
open scoped NNReal
noncomputable section
namespace Reifenberg.CutoffData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (D : CutoffData c M₁ M₂) {k : ℕ} {δ : ℝ≥0}
  {L : E → ℝ → AffineSubspace ℝ E}
  (hF : IsReifenbergSubspaceFamily k δ c L)

/-- An admissible query with an explicit boundary margin supplies a nearby
actual carrier point and its full sampling ball inside the requested window.
The cutoff estimate is unchanged and no carrier membership of y is assumed. -/
theorem exists_range_limitMap_sampling_center_in_ball
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000)
    {y : E} {s b : ℝ} (hy : y ∈ ball (0 : E) 1)
    (hs : 0 < s) (hsmax : s ≤ 1 / 1000) (hcy : c y ≤ s)
    (hb : b ≤ 1) (hmargin : dist y 0 + 66 * s ≤ b) :
    ∃ p ∈ range (D.limitMap hF),
      dist p y < 2 * s ∧ p ∈ ball (0 : E) b ∧ c p < 21 * s ∧
      0 < 64 * s ∧ 64 * s < 2 ∧ ball p (64 * s) ⊆ ball (0 : E) b := by
  obtain ⟨p, hp, hpy⟩ :=
    D.range_limitMap_inter_ball_two_mul_nonempty hF hsmall hy hs hcy
  have hdist : dist p y < 2 * s := hpy
  have hpball : p ∈ ball (0 : E) b := by
    have ht := dist_triangle p y 0
    change dist p 0 < b
    linarith only [ht, hdist, hmargin, hs]
  have hp1 : p ∈ ball (0 : E) 1 := ball_subset_ball hb hpball
  have hLip := hF.cutoff_lipschitz.dist_le_mul p hp1 y hy
  have hdiff : c p - c y ≤ 10 * dist p y := by
    exact (le_abs_self (c p - c y)).trans
      (by simpa only [Real.dist_eq, NNReal.coe_ofNat] using hLip)
  have hcp : c p < 21 * s := by
    linarith only [hdiff, hdist, hcy]
  refine ⟨p, hp, hdist, hpball, hcp, by positivity,
    by linarith only [hsmax], ?_⟩
  intro z hz
  have hzp : dist z p < 64 * s := hz
  change dist z 0 < b
  have ht := (dist_triangle z p 0).trans
    (add_le_add le_rfl (dist_triangle p y 0))
  linarith only [ht, hzp, hdist, hmargin]

/-- A small admissible interior query has a nearby point of the actual limit
range whose radius-64s sampling ball remains in B3/4. The cutoff there is
strictly below 21s. The source query need not itself belong to the carrier. -/
theorem exists_range_limitMap_sampling_center
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000)
    {y : E} {s : ℝ} (hy : y ∈ ball (0 : E) (5 / 8))
    (hs : 0 < s) (hsmax : s ≤ 1 / 1000) (hcy : c y ≤ s) :
    ∃ p ∈ range (D.limitMap hF),
      dist p y < 2 * s ∧ p ∈ ball (0 : E) (3 / 4) ∧ c p < 21 * s ∧
      0 < 64 * s ∧ 64 * s < 2 ∧ ball p (64 * s) ⊆ ball (0 : E) (3 / 4) := by
  have hy1 : y ∈ ball (0 : E) 1 :=
    ball_subset_ball (by norm_num : (5 / 8 : ℝ) ≤ 1) hy
  have hmargin : dist y 0 + 66 * s ≤ (3 / 4 : ℝ) := by
    have hy0 : dist y 0 < 5 / 8 := hy
    linarith only [hy0, hsmax]
  exact D.exists_range_limitMap_sampling_center_in_ball hF hsmall hy1 hs hsmax hcy
    (by norm_num : (3 / 4 : ℝ) ≤ 1) hmargin

/-- The same sampling point for the canonical floor belongs to precisely the
original finite image at N+1. The constant coarse plane supplies the seed
identity; the cutoff, derivative budgets and selected planes are retained. -/
theorem exists_finiteImage_sampling_center_of_canonical_prefix
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000)
    (P : AffineSubspace ℝ E)
    (hcoarse : ∀ r, 1 ≤ r → r < 2 → L 0 r = P)
    (N : ℕ) (hN : 0 < N) {y : E} {s : ℝ}
    (hy : y ∈ ball (0 : E) (5 / 8))
    (hs : 0 < s) (hsmax : s ≤ 1 / 1000)
    (hcy : max (c y) (2 * (1 / 1000 : ℝ) ^ N) ≤ s) :
    ∃ p ∈ D.finiteImage hF (N + 1),
      p ∈ range ((D.truncate N).limitMap (hF.max_stage_cutoff N hN)) ∧
      dist p y < 2 * s ∧ p ∈ ball (0 : E) (3 / 4) ∧
      max (c p) (2 * (1 / 1000 : ℝ) ^ N) < 21 * s ∧
      0 < 64 * s ∧ 64 * s < 2 ∧ ball p (64 * s) ⊆ ball (0 : E) (3 / 4) := by
  have hFN := hF.max_stage_cutoff N hN
  have hfloor : 2 * (1 / 1000 : ℝ) ^ N < 2 :=
    (le_max_right (c 0) _).trans_lt
      (hFN.cutoff_bounds 0 (mem_ball_self (by norm_num))).2
  have hseed : L 0 ((c 0 + 2) / 2) =
      L 0 ((max (c 0) (2 * (1 / 1000 : ℝ) ^ N) + 2) / 2) :=
    hF.seed_eq_max_cutoff_of_constant_coarse (by positivity) hfloor P hcoarse
  obtain ⟨p, hp, hdist, hpball, hcp, hS, hS2, hball⟩ :=
    (D.truncate N).exists_range_limitMap_sampling_center hFN hsmall hy hs hsmax hcy
  have hpfinite : p ∈ D.finiteImage hF (N + 1) := by
    rw [← D.range_limitMap_truncate_eq_finiteImage hF N hN hseed]
    exact hp
  exact ⟨p, hpfinite, hp, hdist, hpball, hcp, hS, hS2, hball⟩

end Reifenberg.CutoffData
end
