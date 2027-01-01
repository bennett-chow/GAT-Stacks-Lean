/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.AffineGraphCoordinates
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Constructions
import Mathlib.Tactic

/-!
# Relative closedness and interior coverage of full normal graphs

A full normal graph is relatively closed in its centered ambient ball. A
derivative bound supplies an explicit inner disk, retained under any ambient
truncation containing the smaller ball. These statements use the actual graph
coordinates, with no annular or global projection hypothesis.
Source: Chow--Jiang--Naber, working v59 Chapter8
`l:annular_regions:relative_graph_inner_disk` and Chapter2
`d:graphical_regularity`.
-/

open Set Metric EuclideanGeometry
open scoped NNReal RealInnerProductSpace
noncomputable section

namespace AffineSubspace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A continuous normal graph on the full R-disk, centered at the canonical
projection of x, is relatively closed in B_R(x). Neither finite dimensionality
nor positivity of R is required; empty balls are allowed. -/
theorem isClosed_normalGraph_in_ball
    (P : AffineSubspace ℝ E) [P.direction.HasOrthogonalProjection] [Nonempty P]
    (x : E) {R : ℝ} {g : P.direction → P.directionᗮ}
    (hg : ContinuousOn g (ball 0 R)) :
    IsClosed ((Subtype.val : ball x R → E) ⁻¹'
      ((fun v : P.direction => (orthogonalProjection P x : E) +
        (v : E) + (g v : E)) '' ball 0 R)) := by
  let q : E := orthogonalProjection P x
  let A : ball x R → P.direction := fun y =>
    P.direction.orthogonalProjectionOnto ((y : E) - x)
  have hA : Continuous A :=
    P.direction.orthogonalProjectionOnto.continuous.comp
      (continuous_subtype_val.sub continuous_const)
  have hAdisk (y : ball x R) : A y ∈ ball (0 : P.direction) R := by
    rw [mem_ball_zero_iff]
    have hn := P.direction.norm_orthogonalProjectionOnto_apply_le ((y : E) - x)
    exact hn.trans_lt (by simpa only [mem_ball, dist_eq_norm] using y.property)
  have hgA : Continuous (fun y : ball x R => g (A y)) :=
    hg.comp_continuous hA hAdisk
  have hG : Continuous (fun y : ball x R => q + (A y : E) + (g (A y) : E)) :=
    (continuous_const.add (P.direction.subtypeL.continuous.comp hA)).add
      (P.directionᗮ.subtypeL.continuous.comp hgA)
  have hset :
      ((Subtype.val : ball x R → E) ⁻¹'
        ((fun v : P.direction => q + (v : E) + (g v : E)) '' ball 0 R)) =
      {y : ball x R | q + (A y : E) + (g (A y) : E) = (y : E)} := by
    ext y
    constructor
    · rintro ⟨v, _hv, hvy⟩
      have hAv : A y = v := by
        dsimp only [A]
        rw [← hvy]
        exact P.orthogonalProjectionOnto_graph_point_sub_base x v (g v)
      change q + (A y : E) + (g (A y) : E) = (y : E)
      rw [hAv]
      exact hvy
    · intro hy
      exact ⟨A y, hAdisk y, hy⟩
  change IsClosed ((Subtype.val : ball x R → E) ⁻¹'
    ((fun v : P.direction => q + (v : E) + (g v : E)) '' ball 0 R))
  rw [hset]
  exact isClosed_eq hG continuous_subtype_val

end AffineSubspace

namespace Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Bounded derivative on the open parameter ball supplies a full inner graph
inside each ambient small ball. The center need only be the actual zero-parameter
graph point; no orthogonal-projection or completeness assumption is needed here.
Differentiability suffices, so a C¹ graph is a special case. -/
theorem normalGraph_image_small_ball_subset
    (P : Submodule ℝ E) (q x : E) {R s : ℝ} {δ : ℝ≥0} {g : P → Pᗮ}
    (hg : DifferentiableOn ℝ g (ball 0 R))
    (hδ : ∀ v ∈ ball (0 : P) R, ‖fderiv ℝ g v‖ ≤ (δ : ℝ))
    (hcenter : q + (g 0 : E) = x) (hs : 0 < s) (hsR : s ≤ R) :
    (fun v : P => q + (v : E) + (g v : E)) ''
        ball 0 (s / Real.sqrt (1 + (δ : ℝ) ^ 2)) ⊆
      ((fun v : P => q + (v : E) + (g v : E)) '' ball 0 R) ∩ ball x s := by
  let C : ℝ := Real.sqrt (1 + (δ : ℝ) ^ 2)
  have hCpos : 0 < C := Real.sqrt_pos.mpr (by positivity)
  have hCsq : C ^ 2 = 1 + (δ : ℝ) ^ 2 := Real.sq_sqrt (by positivity)
  have hCge : 1 ≤ C := by
    nlinarith only [hCsq, hCpos, sq_nonneg (δ : ℝ)]
  have hradius : s / C ≤ s := by
    apply (div_le_iff₀ hCpos).mpr
    nlinarith only [hs, hCge]
  have hR : 0 < R := hs.trans_le hsR
  have hzero : (0 : P) ∈ ball (0 : P) R := mem_ball_self hR
  have hdiff (v : P) (hv : v ∈ ball (0 : P) R) : DifferentiableAt ℝ g v :=
    hg.differentiableAt (isOpen_ball.mem_nhds hv)
  rintro y ⟨v, hv, rfl⟩
  have hvn : ‖v‖ < s / C := by simpa only [mem_ball_zero_iff] using hv
  have hvR : v ∈ ball (0 : P) R := by
    rw [mem_ball_zero_iff]
    exact hvn.trans_le (hradius.trans hsR)
  refine ⟨⟨v, hvR, rfl⟩, ?_⟩
  have hnormal : ‖g v - g 0‖ ≤ (δ : ℝ) * ‖v‖ := by
    simpa only [sub_zero] using
      (convex_ball (0 : P) R).norm_image_sub_le_of_norm_fderiv_le
        hdiff hδ hzero hvR
  have hnormalSq : ‖g v - g 0‖ ^ 2 ≤ (δ : ℝ) ^ 2 * ‖v‖ ^ 2 := by
    have hh := mul_self_le_mul_self (norm_nonneg (g v - g 0)) hnormal
    nlinarith only [hh]
  have horth : inner ℝ (v : E) ((g v - g 0 : Pᗮ) : E) = 0 :=
    P.inner_right_of_mem_orthogonal v.property (g v - g 0).property
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_real horth
  simp only [Submodule.norm_coe] at hpyth
  have hsub : q + (v : E) + (g v : E) - x =
      (v : E) + ((g v - g 0 : Pᗮ) : E) := by
    rw [← hcenter]
    simp only [Submodule.coe_sub]
    abel
  have hnorm : ‖q + (v : E) + (g v : E) - x‖ ≤ C * ‖v‖ := by
    rw [hsub]
    have hsq : ‖(v : E) + ((g v - g 0 : Pᗮ) : E)‖ ^ 2 ≤
        (C * ‖v‖) ^ 2 := by
      rw [mul_pow, hCsq]
      nlinarith only [hpyth, hnormalSq]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hCpos.le (norm_nonneg v))).mp hsq
  have hstrict : C * ‖v‖ < s := by
    exact (mul_comm C ‖v‖).trans_lt ((lt_div_iff₀ hCpos).mp hvn)
  change dist (q + (v : E) + (g v : E)) x < s
  rw [dist_eq_norm]
  exact hnorm.trans_lt hstrict

end Submodule

namespace AffineSubspace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A relative graph equality retains interior full-disk coverage. This is a
thin application of the two coordinate facts, not a new annular definition.
The upper inclusion also recovers the parameter radius from the ambient radius. -/
theorem relative_normalGraph_interior_coverage
    (P : AffineSubspace ℝ E) [P.direction.HasOrthogonalProjection] [Nonempty P]
    (x : E) {T D : Set E} {R s : ℝ} {δ : ℝ≥0}
    {g : P.direction → P.directionᗮ}
    (hx : x ∈ T) (hg : DifferentiableOn ℝ g (ball 0 R))
    (hδ : ∀ v ∈ ball (0 : P.direction) R, ‖fderiv ℝ g v‖ ≤ (δ : ℝ))
    (hs : 0 < s) (hsR : s ≤ R) (hinside : ball x s ⊆ D)
    (hclip : T ∩ ball x R =
      ((fun v : P.direction => (orthogonalProjection P x : E) +
        (v : E) + (g v : E)) '' ball 0 R) ∩ ball x R ∩ D) :
    let G : P.direction → E := fun v =>
      (orthogonalProjection P x : E) + (v : E) + (g v : E)
    G '' ball 0 (s / Real.sqrt (1 + (δ : ℝ) ^ 2)) ⊆ T ∩ ball x s ∧
      T ∩ ball x s ⊆ G '' ball 0 s := by
  let q : E := orthogonalProjection P x
  let G : P.direction → E := fun v => q + (v : E) + (g v : E)
  change G '' ball 0 (s / Real.sqrt (1 + (δ : ℝ) ^ 2)) ⊆ T ∩ ball x s ∧
    T ∩ ball x s ⊆ G '' ball 0 s
  have hR : 0 < R := hs.trans_le hsR
  have hxclip : x ∈ T ∩ ball x R := ⟨hx, mem_ball_self hR⟩
  rw [hclip] at hxclip
  obtain ⟨v, _hv, hvx⟩ := hxclip.1.1
  dsimp only at hvx
  have hvzero : v = 0 := by
    have hh := P.norm_tangent_le_dist_graph_point x v (g v)
    rw [hvx, dist_self] at hh
    exact norm_eq_zero.mp (le_antisymm hh (norm_nonneg v))
  have hcenter : q + (g 0 : E) = x := by
    simpa only [hvzero, Submodule.coe_zero, add_zero] using hvx
  have hcover := P.direction.normalGraph_image_small_ball_subset q x hg hδ hcenter hs hsR
  constructor
  · intro y hy
    obtain ⟨hyG, hys⟩ := hcover hy
    have hyR : y ∈ ball x R := ball_subset_ball hsR hys
    have hyT : y ∈ T ∩ ball x R := by
      rw [hclip]
      exact ⟨⟨hyG, hyR⟩, hinside hys⟩
    exact ⟨hyT.1, hys⟩
  · intro y hy
    have hyR : y ∈ T ∩ ball x R := ⟨hy.1, ball_subset_ball hsR hy.2⟩
    rw [hclip] at hyR
    obtain ⟨v, _hv, hGv⟩ := hyR.1.1
    dsimp only at hGv
    refine ⟨v, ?_, hGv⟩
    rw [mem_ball_zero_iff]
    have hh := P.norm_tangent_le_dist_graph_point x v (g v)
    rw [hGv] at hh
    exact hh.trans_lt hy.2

end AffineSubspace
