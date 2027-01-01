/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.OpenEmbeddingFamilyInverse
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.Topology.Order.Compact

/-! # Actual embedding comparison and its contained-ball radius

The comparison is the actual inverse coordinate of g applied to h. Its radius
is the minimum norm on the image of the boundary sphere, not the supremum norm
on the image of the disk. The characterization below proves it is exactly the
largest radius of a closed ball contained in the actual disk image.

Reference: J. M. Kister, *Microbundles are Fibre Bundles*, Annals of Mathematics
(2) 80 (1964), definition on p.190 and Proposition 3 on pp.192--193; the useful
lemma using these radii starts on p.191. Primary source inspected:
`work/ks-references/Kister1964Microbundles.pdf`,
https://www.maths.gla.ac.uk/~mpowell/Kister%201964.pdf.

The finite-radius characterization assumes a nontrivial real model. In rank
zero the image disk is the entire singleton model, so every nonnegative radius
fits and there is no largest real radius. The separate rank-zero microbundle
construction remains the appropriate endpoint for that case.

The comparison family assumes global range nesting, a useful special case.
Proposition 3 itself permits only the relevant disk image to lie in g's range;
that more general varying-domain parameter space is not asserted here.
-/

public section
noncomputable section

open Set Topology Metric
open scoped Pointwise

namespace Smoothability.OpenEmbeddingFamily

section Comparison

variable {P E : Type*} [TopologicalSpace P] [TopologicalSpace E]

/-- The original comparison g_p^{-1}h_p, evaluated only at actual image points. -/
@[expose] def comparison (g h : C(P, C(E, E)))
    (hg : ∀ p, IsOpenEmbedding (g p))
    (hrange : ∀ p, range (h p) ⊆ range (g p)) (p : P) (x : E) : E :=
  inverseCoordinate g hg ⟨(p, h p x), hrange p ⟨x, rfl⟩⟩

/-- Applying the original g to the comparison recovers the original h. -/
theorem apply_comparison (g h : C(P, C(E, E)))
    (hg : ∀ p, IsOpenEmbedding (g p))
    (hrange : ∀ p, range (h p) ⊆ range (g p)) (p : P) (x : E) :
    g p (comparison g h hg hrange p x) = h p x :=
  apply_inverseCoordinate g hg ⟨(p, h p x), hrange p ⟨x, rfl⟩⟩

/-- If h is also an open embedding, the actual comparison is an open embedding. -/
theorem isOpenEmbedding_comparison (g h : C(P, C(E, E)))
    (hg : ∀ p, IsOpenEmbedding (g p))
    (hrange : ∀ p, range (h p) ⊆ range (g p))
    (hh : ∀ p, IsOpenEmbedding (h p)) (p : P) :
    IsOpenEmbedding (comparison g h hg hrange p) := by
  apply IsOpenEmbedding.of_comp _ (hg p)
  have heq : (g p) ∘ comparison g h hg hrange p = h p :=
    funext (apply_comparison g h hg hrange p)
  rw [heq]
  exact hh p

variable [Zero E]

/-- Origin preservation follows from the original equations and g's injectivity. -/
theorem comparison_zero (g h : C(P, C(E, E)))
    (hg : ∀ p, IsOpenEmbedding (g p))
    (hrange : ∀ p, range (h p) ⊆ range (g p))
    (hgzero : ∀ p, g p 0 = 0) (hhzero : ∀ p, h p 0 = 0) (p : P) :
    comparison g h hg hrange p 0 = 0 := by
  apply (hg p).injective
  exact (apply_comparison g h hg hrange p 0).trans
    ((hhzero p).trans (hgzero p).symm)

end Comparison

section ContinuousComparison

variable {P E : Type*} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Comparison is jointly continuous on the original parameter-by-model product.
No embedding or origin-preservation assumption on h is needed for continuity. -/
theorem continuous_comparison (g h : C(P, C(E, E)))
    (hg : ∀ p, IsOpenEmbedding (g p))
    (hrange : ∀ p, range (h p) ⊆ range (g p))
    (hgzero : ∀ p, g p 0 = 0) :
    Continuous fun z : P × E => comparison g h hg hrange z.1 z.2 := by
  let j : P × E → incidence g :=
    fun z => ⟨(z.1, h z.1 z.2), hrange z.1 ⟨z.2, rfl⟩⟩
  have hj : Continuous j :=
    (continuous_fst.prodMk (ContinuousMap.continuous_uncurry_of_continuous h)).subtype_mk _
  exact (continuous_inverseCoordinate g hg g.continuous hgzero).comp hj

/-- The actual comparison as a compact-open continuous family. -/
@[expose] def comparisonFamily (g h : C(P, C(E, E)))
    (hg : ∀ p, IsOpenEmbedding (g p))
    (hrange : ∀ p, range (h p) ⊆ range (g p))
    (hgzero : ∀ p, g p 0 = 0) : C(P, C(E, E)) :=
  ⟨fun p => ⟨comparison g h hg hrange p,
      (continuous_comparison g h hg hrange hgzero).comp
        (continuous_const.prodMk continuous_id)⟩,
    ContinuousMap.continuous_of_continuous_uncurry _
      (continuous_comparison g h hg hrange hgzero)⟩

/-- The bundled family retains the exact incidence-space inverse coordinate. -/
theorem comparisonFamily_apply (g h : C(P, C(E, E)))
    (hg : ∀ p, IsOpenEmbedding (g p))
    (hrange : ∀ p, range (h p) ⊆ range (g p))
    (hgzero : ∀ p, g p 0 = 0) (p : P) (x : E) :
    comparisonFamily g h hg hrange hgzero p x =
      inverseCoordinate g hg ⟨(p, h p x), hrange p ⟨x, rfl⟩⟩ := rfl

end ContinuousComparison

end Smoothability.OpenEmbeddingFamily

namespace Smoothability.EmbeddingRadius

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The minimum norm of the original image of the sphere of radius a,
parameterized by the fixed original unit sphere. -/
@[expose] def sphereMinimum (k : C(E, E)) (a : ℝ) : ℝ :=
  sInf ((fun x : E => ‖k (a • x)‖) '' sphere (0 : E) 1)

variable [FiniteDimensional ℝ E] [Nontrivial E]

/-- The normalized boundary minimum is attained on the actual unit sphere. -/
theorem sphereMinimum_attained (k : C(E, E)) (a : ℝ) :
    ∃ x ∈ sphere (0 : E) 1, sphereMinimum k a = ‖k (a • x)‖ :=
  (isCompact_sphere (0 : E) 1).exists_sInf_image_eq
    (NormedSpace.sphere_nonempty.mpr zero_le_one)
    ((k.continuous.comp (continuous_const.smul continuous_id)).norm.continuousOn)

/-- The boundary minimum is nonnegative. -/
theorem sphereMinimum_nonneg (k : C(E, E)) (a : ℝ) : 0 ≤ sphereMinimum k a := by
  obtain ⟨x, _, hx⟩ := sphereMinimum_attained k a
  rw [hx]
  exact norm_nonneg _

/-- Every original boundary point has norm at least the boundary minimum. -/
theorem sphereMinimum_le_on_sphere (k : C(E, E)) (a : ℝ) (ha : 0 ≤ a)
    {y : E} (hy : y ∈ sphere (0 : E) a) : sphereMinimum k a ≤ ‖k y‖ := by
  have hs : a • sphere (0 : E) 1 = sphere (0 : E) a := by
    simpa only [smul_zero, Real.norm_of_nonneg ha, mul_one] using
      (smul_sphere a (0 : E) zero_le_one)
  rw [← hs] at hy
  obtain ⟨x, hx, rfl⟩ := mem_smul_set.mp hy
  exact csInf_le
    (((isCompact_sphere (0 : E) 1).image
      ((k.continuous.comp (continuous_const.smul continuous_id)).norm)).bddBelow)
    ⟨x, hx, rfl⟩

/-- Zero radius gives exactly zero for an original origin-fixing map. -/
theorem sphereMinimum_zero (k : C(E, E)) (hkzero : k 0 = 0) :
    sphereMinimum k 0 = 0 := by
  obtain ⟨x, _, hx⟩ := sphereMinimum_attained k 0
  rw [hx, zero_smul, hkzero, norm_zero]

/-- Injectivity makes the boundary minimum positive at every positive radius. -/
theorem sphereMinimum_pos (k : C(E, E)) (hk : Function.Injective k)
    (hkzero : k 0 = 0) (a : ℝ) (ha : 0 < a) : 0 < sphereMinimum k a := by
  obtain ⟨x, hx, hmin⟩ := sphereMinimum_attained k a
  rw [hmin]
  apply norm_pos_iff.mpr
  intro hzero
  have hz : a • x = 0 := hk (hzero.trans hkzero.symm)
  have hxnorm : ‖x‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hx
  have hnorm : ‖a • x‖ = a := by
    rw [norm_smul, Real.norm_of_nonneg ha.le, hxnorm, mul_one]
  rw [hz, norm_zero] at hnorm
  exact (ne_of_gt ha) hnorm.symm

/-- A connected ball cannot escape the original open image before reaching
its boundary sphere, whose norm is bounded below by the actual minimum. -/
theorem ball_sphereMinimum_subset_image_ball (k : C(E, E))
    (hk : IsOpenEmbedding k) (hkzero : k 0 = 0) (a : ℝ) (ha : 0 < a) :
    ball (0 : E) (sphereMinimum k a) ⊆ k '' ball (0 : E) a := by
  have hr := sphereMinimum_pos k hk.injective hkzero a ha
  intro y hy
  by_contra hyout
  have hmeets :
      (ball (0 : E) (sphereMinimum k a) ∩ k '' ball (0 : E) a).Nonempty :=
    ⟨0, mem_ball_self hr, ⟨0, mem_ball_self ha, hkzero⟩⟩
  obtain ⟨z, hz, hzfront⟩ :=
    (isPreconnected_ball (x := (0 : E)) (r := sphereMinimum k a)).inter_frontier_nonempty
      hmeets ⟨y, hy, hyout⟩
  obtain ⟨x, hx, hkx⟩ :=
    Smoothability.frontier_image_ball_subset_image_sphere k hk.isOpenMap a hzfront
  have hbound := sphereMinimum_le_on_sphere k a ha.le hx
  rw [hkx] at hbound
  have hzsmall : ‖z‖ < sphereMinimum k a := by
    simpa only [mem_ball, dist_zero_right] using hz
  exact (not_le_of_gt hzsmall) hbound

/-- The closed ball of the boundary-minimum radius lies in the actual compact
disk image, including the original zero-radius case. -/
theorem closedBall_sphereMinimum_subset_image_closedBall (k : C(E, E))
    (hk : IsOpenEmbedding k) (hkzero : k 0 = 0) (a : ℝ) (ha : 0 ≤ a) :
    closedBall (0 : E) (sphereMinimum k a) ⊆ k '' closedBall (0 : E) a := by
  rcases eq_or_lt_of_le ha with (ha0 | hapos)
  · subst a
    simpa only [sphereMinimum_zero k hkzero, closedBall_zero, image_singleton, hkzero]
      using (Subset.rfl : ({0} : Set E) ⊆ {0})
  · have hr := sphereMinimum_pos k hk.injective hkzero a hapos
    rw [← closure_ball (0 : E) hr.ne']
    exact closure_minimal
      ((ball_sphereMinimum_subset_image_ball k hk hkzero a hapos).trans
        (image_mono ball_subset_closedBall))
      (((isCompact_closedBall (0 : E) a).image k.continuous).isClosed)

/-- No larger original ball lies in the disk image. The minimizing boundary
point cannot be interior: original injectivity pulls interior back into the
interior of the original closed ball. -/
theorem le_sphereMinimum_of_closedBall_subset (k : C(E, E))
    (hk : IsOpenEmbedding k) (a : ℝ) (ha : 0 ≤ a) (r : ℝ)
    (hsub : closedBall (0 : E) r ⊆ k '' closedBall (0 : E) a) :
    r ≤ sphereMinimum k a := by
  by_contra hnot
  have hr : sphereMinimum k a < r := lt_of_not_ge hnot
  obtain ⟨x, hx, hmin⟩ := sphereMinimum_attained k a
  have hxnorm : ‖x‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hx
  have hscaled : ‖a • x‖ = a := by
    rw [norm_smul, Real.norm_of_nonneg ha, hxnorm, mul_one]
  have hball : k (a • x) ∈ ball (0 : E) r := by
    rw [mem_ball, dist_zero_right]
    exact hmin.symm.trans_lt hr
  have hint : k (a • x) ∈ interior (k '' closedBall (0 : E) a) :=
    interior_mono (ball_subset_closedBall.trans hsub)
      (by rwa [isOpen_ball.interior_eq])
  have hpre : a • x ∈ k ⁻¹' interior (k '' closedBall (0 : E) a) := hint
  rw [hk.isOpenMap.preimage_interior_eq_interior_preimage k.continuous,
    preimage_image_eq _ hk.injective, interior_closedBall'] at hpre
  have hsmall : ‖a • x‖ < a := by
    simpa only [mem_ball, dist_zero_right] using hpre
  exact (ne_of_lt hsmall) hscaled

/-- Exact characterization of Kister's original contained-ball radius. -/
theorem closedBall_subset_image_closedBall_iff (k : C(E, E))
    (hk : IsOpenEmbedding k) (hkzero : k 0 = 0) (a : ℝ) (ha : 0 ≤ a) (r : ℝ) :
    closedBall (0 : E) r ⊆ k '' closedBall (0 : E) a ↔ r ≤ sphereMinimum k a := by
  constructor
  · exact le_sphereMinimum_of_closedBall_subset k hk a ha r
  · intro hr
    exact (closedBall_subset_closedBall hr).trans
      (closedBall_sphereMinimum_subset_image_closedBall k hk hkzero a ha)

/-- The boundary minimum is the maximum of the actual contained-ball radii. -/
theorem isGreatest_containedBallRadii (k : C(E, E))
    (hk : IsOpenEmbedding k) (hkzero : k 0 = 0) (a : ℝ) (ha : 0 ≤ a) :
    IsGreatest {r : ℝ | closedBall (0 : E) r ⊆ k '' closedBall (0 : E) a}
      (sphereMinimum k a) :=
  ⟨closedBall_sphereMinimum_subset_image_closedBall k hk hkzero a ha,
    fun _ hr => le_sphereMinimum_of_closedBall_subset k hk a ha _ hr⟩

/-- The original contained-ball radius grows strictly with the source radius.
A minimizing outer boundary point cannot lie in the inner compact image. -/
theorem sphereMinimum_lt_sphereMinimum (k : C(E, E))
    (hk : IsOpenEmbedding k) (hkzero : k 0 = 0) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) : sphereMinimum k a < sphereMinimum k b := by
  by_contra hnot
  have hle : sphereMinimum k b ≤ sphereMinimum k a := le_of_not_gt hnot
  obtain ⟨x, hx, hmin⟩ := sphereMinimum_attained k b
  have hxnorm : ‖x‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hx
  have hscaled : ‖b • x‖ = b := by
    rw [norm_smul, Real.norm_of_nonneg (ha.trans hab.le), hxnorm, mul_one]
  have hball : k (b • x) ∈ closedBall (0 : E) (sphereMinimum k a) := by
    rw [mem_closedBall, dist_zero_right, ← hmin]
    exact hle
  obtain ⟨y, hy, heq⟩ :=
    closedBall_sphereMinimum_subset_image_closedBall k hk hkzero a ha hball
  have hxy : y = b • x := hk.injective heq
  have hnorm : ‖y‖ ≤ a := by simpa only [mem_closedBall, dist_zero_right] using hy
  rw [hxy, hscaled] at hnorm
  exact (not_le_of_gt hab) hnorm

omit [Nontrivial E] in
/-- Simultaneous continuity uses the existing minimum-on-a-compact-set theorem
on the fixed original unit sphere. No embedding or sign premise is needed here. -/
theorem continuous_sphereMinimum {P : Type*} [TopologicalSpace P]
    (k : C(P, C(E, E))) (a : C(P, ℝ)) :
    Continuous fun p => sphereMinimum (k p) (a p) :=
  (isCompact_sphere (0 : E) 1).continuous_sInf
    (((ContinuousMap.continuous_uncurry_of_continuous k).comp
      (continuous_fst.prodMk
        ((a.continuous.comp continuous_fst).smul continuous_snd))).norm)

end Smoothability.EmbeddingRadius

namespace Smoothability.OpenEmbeddingFamily

variable {P E : Type*} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The exact contained-ball radius of the original comparison g_p^{-1}h_p.
Its geometric characterization is provided below for genuine h embeddings. -/
@[expose] def comparisonInradius (g h : C(P, C(E, E)))
    (hg : ∀ p, IsOpenEmbedding (g p))
    (hrange : ∀ p, range (h p) ⊆ range (g p))
    (hgzero : ∀ p, g p 0 = 0) (a : C(P, ℝ)) (p : P) : ℝ :=
  EmbeddingRadius.sphereMinimum (comparisonFamily g h hg hrange hgzero p) (a p)

/-- The actual comparison radius varies continuously, including at a=0. -/
theorem continuous_comparisonInradius (g h : C(P, C(E, E)))
    (hg : ∀ p, IsOpenEmbedding (g p))
    (hrange : ∀ p, range (h p) ⊆ range (g p))
    (hgzero : ∀ p, g p 0 = 0) (a : C(P, ℝ)) :
    Continuous (comparisonInradius g h hg hrange hgzero a) :=
  EmbeddingRadius.continuous_sphereMinimum (comparisonFamily g h hg hrange hgzero) a

variable [Nontrivial E]

/-- In the actual positive-rank embedding setting, this continuous radius is
exactly the maximum radius of a ball contained in g_p^{-1}h_p(D_{a(p)}). -/
theorem comparisonInradius_isGreatest (g h : C(P, C(E, E)))
    (hg : ∀ p, IsOpenEmbedding (g p))
    (hrange : ∀ p, range (h p) ⊆ range (g p))
    (hgzero : ∀ p, g p 0 = 0) (hh : ∀ p, IsOpenEmbedding (h p))
    (hhzero : ∀ p, h p 0 = 0) (a : C(P, ℝ)) (ha : ∀ p, 0 ≤ a p) (p : P) :
    IsGreatest {r : ℝ | closedBall (0 : E) r ⊆
      comparison g h hg hrange p '' closedBall (0 : E) (a p)}
      (comparisonInradius g h hg hrange hgzero a p) :=
  EmbeddingRadius.isGreatest_containedBallRadii
    (comparisonFamily g h hg hrange hgzero p)
    (isOpenEmbedding_comparison g h hg hrange hh p)
    (comparison_zero g h hg hrange hgzero hhzero p) (a p) (ha p)

end Smoothability.OpenEmbeddingFamily
