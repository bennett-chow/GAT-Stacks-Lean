/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.EmbeddingComparisonRadius

/-! # Disk-local actual inverse radius

Only the image of the specified disk must lie in the actual embedding range.
The inverse is evaluated on the literal incidence, using the normalized unit
sphere. There is no extension of the inverse comparison to the entire model.
The minimum is jointly continuous and is characterized as the largest radius
of a ball contained in the original preimage of the original disk image.

This supplies the disk-local radius of J. M. Kister, *Microbundles are Fibre
Bundles*, Annals of Mathematics (2) 80 (1964), Proposition 3, pp.192--193,
and the reverse disk-local radius in the useful lemma on p.191. The primary
scan is `work/ks-references/Kister1964Microbundles.pdf`,
https://www.maths.gla.ac.uk/~mpowell/Kister%201964.pdf.
Nontriviality is required only for the finite-radius geometric statements.
-/

public section
noncomputable section

open Set Topology Metric
open scoped Pointwise

namespace Smoothability.LocalComparisonRadius

variable {P E : Type*} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The original unit sphere, with its original subspace topology. -/
abbrev UnitSphere (E : Type*) [NormedAddCommGroup E] := sphere (0 : E) 1

/-- Normalizing a nonnegative disk radius preserves membership in that disk. -/
theorem scaledUnitSphere_mem_closedBall (r : ℝ) (hr : 0 ≤ r) (u : UnitSphere E) :
    r • u.val ∈ closedBall (0 : E) r := by
  have hu : ‖u.val‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using u.property
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr, hu, mul_one]

variable (g h : C(P, C(E, E))) (hg : ∀ p, IsOpenEmbedding (g p))
  (a : C(P, ℝ)) (ha : ∀ p, 0 ≤ a p)
  (hdom : ∀ p, h p '' closedBall (0 : E) (a p) ⊆ range (g p))

/-- The normalized boundary target belongs to the actual incidence of g. -/
@[expose] def boundaryIncidence (z : P × UnitSphere E) : OpenEmbeddingFamily.incidence g :=
  ⟨(z.1, h z.1 (a z.1 • z.2.val)),
    hdom z.1 ⟨a z.1 • z.2.val, scaledUnitSphere_mem_closedBall (a z.1) (ha z.1) z.2, rfl⟩⟩

/-- The actual inverse boundary point; it is defined only at justified image points. -/
@[expose] def boundaryPoint (p : P) (u : UnitSphere E) : E :=
  OpenEmbeddingFamily.inverseCoordinate g hg (boundaryIncidence g h a ha hdom (p, u))

/-- The original g-image is exactly the supplied original h-image. -/
theorem apply_boundaryPoint (p : P) (u : UnitSphere E) :
    g p (boundaryPoint g h hg a ha hdom p u) = h p (a p • u.val) :=
  OpenEmbeddingFamily.apply_inverseCoordinate g hg (boundaryIncidence g h a ha hdom (p, u))

/-- The boundary minimum uses the original inverse points, with no global inverse extension. -/
@[expose] def boundaryMinimum (p : P) : ℝ :=
  sInf (range fun u : UnitSphere E => ‖boundaryPoint g h hg a ha hdom p u‖)

/-- Every actual inverse boundary point bounds the minimum from above. -/
theorem boundaryMinimum_le_boundaryPoint (p : P) (u : UnitSphere E) :
    boundaryMinimum g h hg a ha hdom p ≤ ‖boundaryPoint g h hg a ha hdom p u‖ := by
  unfold boundaryMinimum
  apply csInf_le ?_ (mem_range_self u)
  refine ⟨0, ?_⟩
  rintro _ ⟨v, rfl⟩
  exact norm_nonneg _

/-- At a fixed parameter, continuity of the original boundary inverse uses
only the original embedding topology, with no origin or finite-dimension premise. -/
theorem continuous_boundaryPoint_at (p : P) :
    Continuous (boundaryPoint g h hg a ha hdom p) := by
  have hc : Continuous fun u : UnitSphere E => h p (a p • u.val) :=
    (h p).continuous.comp (continuous_const.smul continuous_subtype_val)
  apply (hg p).isEmbedding.isInducing.continuous_iff.mpr
  exact hc.congr fun u => (apply_boundaryPoint g h hg a ha hdom p u).symm

variable [FiniteDimensional ℝ E]

/-- The normalized targets vary continuously INTO the literal incidence space. -/
theorem continuous_boundaryIncidence : Continuous (boundaryIncidence g h a ha hdom) :=
  (continuous_fst.prodMk
    ((ContinuousMap.continuous_uncurry_of_continuous h).comp
      (continuous_fst.prodMk
        ((a.continuous.comp continuous_fst).smul
          (continuous_subtype_val.comp continuous_snd))))).subtype_mk _

/-- Joint inverse boundary continuity follows from the proved original inverse theorem.
Embedding and origin preservation of h are unnecessary for this continuity statement. -/
theorem continuous_boundaryPoint (hgzero : ∀ p, g p 0 = 0) :
    Continuous fun z : P × UnitSphere E => boundaryPoint g h hg a ha hdom z.1 z.2 :=
  (OpenEmbeddingFamily.continuous_inverseCoordinate g hg g.continuous hgzero).comp
    (continuous_boundaryIncidence g h a ha hdom)

/-- Disk-local minimum continuity, including the degenerate zero-radius disk.
The parameter topology is arbitrary and only the actual disk-image inclusion is assumed. -/
theorem continuous_boundaryMinimum (hgzero : ∀ p, g p 0 = 0) :
    Continuous (boundaryMinimum g h hg a ha hdom) := by
  let : CompactSpace (UnitSphere E) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  have hc := (isCompact_univ : IsCompact (univ : Set (UnitSphere E))).continuous_sInf
    (f := fun p u => ‖boundaryPoint g h hg a ha hdom p u‖)
    (continuous_boundaryPoint g h hg a ha hdom hgzero).norm
  unfold boundaryMinimum
  simpa only [image_univ] using hc

variable [Nontrivial E]

/-- The minimum is attained at an original unit-sphere point. -/
theorem boundaryMinimum_attained (p : P) :
    ∃ u : UnitSphere E,
      boundaryMinimum g h hg a ha hdom p = ‖boundaryPoint g h hg a ha hdom p u‖ := by
  let : CompactSpace (UnitSphere E) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  let : Nonempty (UnitSphere E) :=
    (NormedSpace.sphere_nonempty (E := E).mpr zero_le_one).coe_sort
  have hc : Continuous fun u : UnitSphere E => ‖boundaryPoint g h hg a ha hdom p u‖ :=
    (continuous_boundaryPoint_at g h hg a ha hdom p).norm
  obtain ⟨u, _, hu⟩ := (isCompact_univ : IsCompact (univ : Set (UnitSphere E))).exists_sInf_image_eq
    (univ_nonempty : (univ : Set (UnitSphere E)).Nonempty) hc.continuousOn
  exact ⟨u, by simpa only [image_univ, boundaryMinimum] using hu⟩

omit [FiniteDimensional ℝ E] [Nontrivial E] in
/-- The actual disk-local minimum is nonnegative, including an empty unit sphere. -/
theorem boundaryMinimum_nonneg (p : P) :
    0 ≤ boundaryMinimum g h hg a ha hdom p := by
  apply Real.sInf_nonneg
  rintro _ ⟨u, rfl⟩
  exact norm_nonneg _

omit [FiniteDimensional ℝ E] in
/-- An arbitrary original inverse sphere point has norm at least the minimum. -/
theorem boundaryMinimum_le_of_boundary (p : P) {x y : E}
    (hy : y ∈ sphere (0 : E) (a p)) (hxy : g p x = h p y) :
    boundaryMinimum g h hg a ha hdom p ≤ ‖x‖ := by
  have hs : a p • sphere (0 : E) 1 = sphere (0 : E) (a p) := by
    simpa only [smul_zero, Real.norm_of_nonneg (ha p), mul_one] using
      (smul_sphere (a p) (0 : E) zero_le_one)
  rw [← hs] at hy
  obtain ⟨u, hu, rfl⟩ := mem_smul_set.mp hy
  have heq : boundaryPoint g h hg a ha hdom p ⟨u, hu⟩ = x :=
    (hg p).injective ((apply_boundaryPoint g h hg a ha hdom p ⟨u, hu⟩).trans hxy.symm)
  rw [← heq]
  exact boundaryMinimum_le_boundaryPoint g h hg a ha hdom p ⟨u, hu⟩

/-- A zero source radius has zero inverse radius for the original origin-fixing maps. -/
theorem boundaryMinimum_eq_zero (hgzero : ∀ p, g p 0 = 0)
    (hhzero : ∀ p, h p 0 = 0) (p : P) (hp : a p = 0) :
    boundaryMinimum g h hg a ha hdom p = 0 := by
  obtain ⟨u, hu⟩ := boundaryMinimum_attained g h hg a ha hdom p
  have hz : boundaryPoint g h hg a ha hdom p u = 0 := by
    apply (hg p).injective
    rw [apply_boundaryPoint, hp, zero_smul, hhzero p, hgzero p]
  rw [hu, hz, norm_zero]

/-- Positive source radius gives positive inverse radius, using actual injectivity. -/
theorem boundaryMinimum_pos (hgzero : ∀ p, g p 0 = 0)
    (hh : ∀ p, IsOpenEmbedding (h p)) (hhzero : ∀ p, h p 0 = 0)
    (p : P) (hp : 0 < a p) : 0 < boundaryMinimum g h hg a ha hdom p := by
  obtain ⟨u, hu⟩ := boundaryMinimum_attained g h hg a ha hdom p
  rw [hu]
  apply norm_pos_iff.mpr
  intro hz
  have him : h p (a p • u.val) = 0 := by
    rw [← apply_boundaryPoint g h hg a ha hdom p u, hz, hgzero p]
  have hv : a p • u.val = 0 := (hh p).injective (him.trans (hhzero p).symm)
  have hunorm : ‖u.val‖ = 1 := by
    simpa only [mem_sphere, dist_zero_right] using u.property
  have hnorm : ‖a p • u.val‖ = a p := by
    rw [norm_smul, Real.norm_of_nonneg (ha p), hunorm, mul_one]
  rw [hv, norm_zero] at hnorm
  exact hp.ne' hnorm.symm

/-- The ball below the minimum stays in the original preimage of the open
disk image. This uses actual frontier crossing, with no inverse extension. -/
theorem ball_boundaryMinimum_subset_preimage_image_ball
    (hgzero : ∀ p, g p 0 = 0) (hh : ∀ p, IsOpenEmbedding (h p))
    (hhzero : ∀ p, h p 0 = 0) (p : P) (hp : 0 < a p) :
    ball (0 : E) (boundaryMinimum g h hg a ha hdom p) ⊆
      g p ⁻¹' (h p '' ball (0 : E) (a p)) := by
  let V : Set E := g p ⁻¹' (h p '' ball (0 : E) (a p))
  let K : Set E := g p ⁻¹' (h p '' closedBall (0 : E) (a p))
  have hVopen : IsOpen V := ((hh p).isOpenMap _ isOpen_ball).preimage (g p).continuous
  have hKclosed : IsClosed K :=
    (((isCompact_closedBall (0 : E) (a p)).image (h p).continuous).isClosed).preimage
      (g p).continuous
  have hclosure : closure V ⊆ K :=
    closure_minimal (preimage_mono (image_mono ball_subset_closedBall)) hKclosed
  have hr := boundaryMinimum_pos g h hg a ha hdom hgzero hh hhzero p hp
  intro y hy
  by_contra hyout
  have hmeets : (ball (0 : E) (boundaryMinimum g h hg a ha hdom p) ∩ V).Nonempty :=
    ⟨0, mem_ball_self hr, ⟨0, mem_ball_self hp, (hhzero p).trans (hgzero p).symm⟩⟩
  have hc := isPreconnected_ball (x := (0 : E))
    (r := boundaryMinimum g h hg a ha hdom p)
  obtain ⟨z, hz, hzfront⟩ := hc.inter_frontier_nonempty hmeets ⟨y, hy, hyout⟩
  obtain ⟨x, hx, hhx⟩ := hclosure hzfront.1
  have hxsphere : x ∈ sphere (0 : E) (a p) := by
    apply mem_sphere.mpr
    refine le_antisymm (mem_closedBall.mp hx) (le_of_not_gt ?_)
    intro hxlt
    apply hzfront.2
    rw [hVopen.interior_eq]
    exact ⟨x, mem_ball.mpr hxlt, hhx⟩
  have hbound := boundaryMinimum_le_of_boundary g h hg a ha hdom p hxsphere hhx.symm
  have hzsmall : ‖z‖ < boundaryMinimum g h hg a ha hdom p := by
    simpa only [mem_ball, dist_zero_right] using hz
  exact (not_le_of_gt hzsmall) hbound

/-- The closed ball of the exact minimum radius lies in the literal original
preimage of the closed disk image, including source radius zero. -/
theorem closedBall_boundaryMinimum_subset_preimage_image_closedBall
    (hgzero : ∀ p, g p 0 = 0) (hh : ∀ p, IsOpenEmbedding (h p))
    (hhzero : ∀ p, h p 0 = 0) (p : P) :
    closedBall (0 : E) (boundaryMinimum g h hg a ha hdom p) ⊆
      g p ⁻¹' (h p '' closedBall (0 : E) (a p)) := by
  rcases eq_or_lt_of_le (ha p) with (hp | hp)
  · have hr := boundaryMinimum_eq_zero g h hg a ha hdom hgzero hhzero p hp.symm
    intro x hx
    rw [hr, closedBall_zero] at hx
    have hx0 : x = 0 := mem_singleton_iff.mp hx
    rw [hx0]
    exact ⟨0, mem_closedBall_self (ha p), (hhzero p).trans (hgzero p).symm⟩
  · have hr := boundaryMinimum_pos g h hg a ha hdom hgzero hh hhzero p hp
    rw [← closure_ball (0 : E) hr.ne']
    exact closure_minimal
      ((ball_boundaryMinimum_subset_preimage_image_ball g h hg a ha hdom
        hgzero hh hhzero p hp).trans (preimage_mono (image_mono ball_subset_closedBall)))
      ((((isCompact_closedBall (0 : E) (a p)).image (h p).continuous).isClosed).preimage
        (g p).continuous)

/-- The original minimizing inverse boundary point prevents any larger ball
from lying in the original preimage. Both original open maps are retained. -/
theorem le_boundaryMinimum_of_closedBall_subset
    (hh : ∀ p, IsOpenEmbedding (h p))
    (p : P) (r : ℝ)
    (hsub : closedBall (0 : E) r ⊆ g p ⁻¹' (h p '' closedBall (0 : E) (a p))) :
    r ≤ boundaryMinimum g h hg a ha hdom p := by
  by_contra hnot
  have hr : boundaryMinimum g h hg a ha hdom p < r := lt_of_not_ge hnot
  obtain ⟨u, hu⟩ := boundaryMinimum_attained g h hg a ha hdom p
  let x : E := boundaryPoint g h hg a ha hdom p u
  have hball : x ∈ ball (0 : E) r := by
    rw [mem_ball, dist_zero_right]
    exact hu.symm.trans_lt hr
  have hint : x ∈ interior (g p ⁻¹' (h p '' closedBall (0 : E) (a p))) :=
    interior_mono (ball_subset_closedBall.trans hsub)
      (by rwa [isOpen_ball.interior_eq])
  have himg : g p x ∈ interior (h p '' closedBall (0 : E) (a p)) :=
    (hg p).isOpenMap.interior_preimage_subset_preimage_interior hint
  change g p (boundaryPoint g h hg a ha hdom p u) ∈ _ at himg
  rw [apply_boundaryPoint] at himg
  have hpre : a p • u.val ∈ h p ⁻¹' interior (h p '' closedBall (0 : E) (a p)) := himg
  rw [(hh p).isOpenMap.preimage_interior_eq_interior_preimage (h p).continuous,
    preimage_image_eq _ (hh p).injective, interior_closedBall'] at hpre
  have hunorm : ‖u.val‖ = 1 := by
    simpa only [mem_sphere, dist_zero_right] using u.property
  have hscaled : ‖a p • u.val‖ = a p := by
    rw [norm_smul, Real.norm_of_nonneg (ha p), hunorm, mul_one]
  have hsmall : ‖a p • u.val‖ < a p := by
    simpa only [mem_ball, dist_zero_right] using hpre
  exact (ne_of_lt hsmall) hscaled

/-- Exact disk-local radius characterization on the original preimage set. -/
theorem closedBall_subset_preimage_image_closedBall_iff
    (hgzero : ∀ p, g p 0 = 0) (hh : ∀ p, IsOpenEmbedding (h p))
    (hhzero : ∀ p, h p 0 = 0) (p : P) (r : ℝ) :
    closedBall (0 : E) r ⊆ g p ⁻¹' (h p '' closedBall (0 : E) (a p)) ↔
      r ≤ boundaryMinimum g h hg a ha hdom p := by
  constructor
  · exact le_boundaryMinimum_of_closedBall_subset g h hg a ha hdom hh p r
  · intro hr
    exact (closedBall_subset_closedBall hr).trans
      (closedBall_boundaryMinimum_subset_preimage_image_closedBall g h hg a ha hdom
        hgzero hh hhzero p)

/-- The continuous disk-local boundary minimum is the actual greatest
contained-ball radius, with no inverse map outside the original disk image. -/
theorem boundaryMinimum_isGreatest
    (hgzero : ∀ p, g p 0 = 0) (hh : ∀ p, IsOpenEmbedding (h p))
    (hhzero : ∀ p, h p 0 = 0) (p : P) :
    IsGreatest {r : ℝ | closedBall (0 : E) r ⊆
      g p ⁻¹' (h p '' closedBall (0 : E) (a p))}
      (boundaryMinimum g h hg a ha hdom p) :=
  ⟨closedBall_boundaryMinimum_subset_preimage_image_closedBall g h hg a ha hdom
      hgzero hh hhzero p,
    fun _ hr => le_boundaryMinimum_of_closedBall_subset g h hg a ha hdom hh p _ hr⟩

/-- An actual disk-image containment bounds the inverse radius. In the useful
lemma, swapping g and h and using g(D_alpha) subset h(D_a) gives gamma<=a. -/
theorem boundaryMinimum_le_of_image_subset_image_closedBall
    (p : P) (b : ℝ)
    (hsub : h p '' closedBall (0 : E) (a p) ⊆ g p '' closedBall (0 : E) b) :
    boundaryMinimum g h hg a ha hdom p ≤ b := by
  obtain ⟨u, hu⟩ := boundaryMinimum_attained g h hg a ha hdom p
  obtain ⟨x, hx, hgx⟩ := hsub
    ⟨a p • u.val, scaledUnitSphere_mem_closedBall (a p) (ha p) u, rfl⟩
  have heq : x = boundaryPoint g h hg a ha hdom p u :=
    (hg p).injective (hgx.trans (apply_boundaryPoint g h hg a ha hdom p u).symm)
  have hnorm : ‖x‖ ≤ b := by simpa only [mem_closedBall, dist_zero_right] using hx
  rw [hu, ← heq]
  exact hnorm

end Smoothability.LocalComparisonRadius
