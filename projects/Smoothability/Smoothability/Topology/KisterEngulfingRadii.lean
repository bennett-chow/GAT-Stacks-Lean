/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.EmbeddingComparisonRadius
public import Smoothability.Topology.LocalComparisonRadius
public import Smoothability.Topology.DegenerateRadialShrink

/-! # The actual three radii in Kister's useful lemma

The forward comparison is the original `g⁻¹h` on the whole model, justified
by the original forward range inclusion. Its contained-ball radii at `a`
and `b` are alpha and beta. The reverse comparison is used only on the
actual disk `g(D_alpha)`, whose containment in `h(D_a)` is proved first.
Its contained-ball radius gamma therefore uses the literal disk-local inverse.

Reference: Kister, *Microbundles are Fibre Bundles*, Annals of Mathematics
(2) 80 (1964), p.191, proof of the useful lemma; contained-ball radius on
p.190 and continuity mechanism in Proposition 3, pp.192--193.
Primary source: `work/ks-references/Kister1964Microbundles.pdf`,
https://www.maths.gla.ac.uk/~mpowell/Kister%201964.pdf.
This module constructs the radii and their original disk containments only.
It does not assert the engulfing isotopy or a microbundle reduction theorem.
-/

public section
noncomputable section

open Set Topology Metric

namespace Smoothability.KisterEngulfingRadii

variable {P E : Type*} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable (g h : C(P, C(E, E))) (hg : ∀ p, IsOpenEmbedding (g p))
  (hrange : ∀ p, range (h p) ⊆ range (g p))
  (hgzero : ∀ p, g p 0 = 0)

/-- The actual forward contained-ball radius, bundled with its proved continuity. -/
@[expose] def forwardRadius (r : C(P, ℝ)) : C(P, ℝ) :=
  ⟨OpenEmbeddingFamily.comparisonInradius g h hg hrange hgzero r,
    OpenEmbeddingFamily.continuous_comparisonInradius g h hg hrange hgzero r⟩

/-- The bundled radius retains the original normalized boundary minimum. -/
theorem forwardRadius_apply (r : C(P, ℝ)) (p : P) :
    forwardRadius g h hg hrange hgzero r p =
      EmbeddingRadius.sphereMinimum
        (OpenEmbeddingFamily.comparisonFamily g h hg hrange hgzero p) (r p) := rfl

variable [Nontrivial E]

theorem forwardRadius_nonneg (r : C(P, ℝ)) (p : P) :
    0 ≤ forwardRadius g h hg hrange hgzero r p :=
  EmbeddingRadius.sphereMinimum_nonneg
    (OpenEmbeddingFamily.comparisonFamily g h hg hrange hgzero p) (r p)

variable (hh : ∀ p, IsOpenEmbedding (h p)) (hhzero : ∀ p, h p 0 = 0)

include hh hhzero

/-- Positive original disk radius gives positive alpha or beta. -/
theorem forwardRadius_pos (r : C(P, ℝ)) (p : P) (hp : 0 < r p) :
    0 < forwardRadius g h hg hrange hgzero r p :=
  EmbeddingRadius.sphereMinimum_pos
    (OpenEmbeddingFamily.comparisonFamily g h hg hrange hgzero p)
    (OpenEmbeddingFamily.isOpenEmbedding_comparison g h hg hrange hh p).injective
    (OpenEmbeddingFamily.comparison_zero g h hg hrange hgzero hhzero p) (r p) hp

/-- The original forward radius vanishes exactly when its nonnegative source does. -/
theorem forwardRadius_eq_zero_iff (r : C(P, ℝ)) (hr : ∀ p, 0 ≤ r p) (p : P) :
    forwardRadius g h hg hrange hgzero r p = 0 ↔ r p = 0 := by
  constructor
  · intro hz
    by_contra hp
    exact (forwardRadius_pos g h hg hrange hgzero hh hhzero r p
      (lt_of_le_of_ne (hr p) (fun hzero => hp hzero.symm))).ne' hz
  · intro hp
    rw [forwardRadius_apply, hp]
    exact EmbeddingRadius.sphereMinimum_zero
      (OpenEmbeddingFamily.comparisonFamily g h hg hrange hgzero p)
      (OpenEmbeddingFamily.comparison_zero g h hg hrange hgzero hhzero p)

/-- The original strict source-radius inequality produces alpha < beta. -/
theorem forwardRadius_lt (a b : C(P, ℝ)) (ha : ∀ p, 0 ≤ a p)
    (hab : ∀ p, a p < b p) (p : P) :
    forwardRadius g h hg hrange hgzero a p < forwardRadius g h hg hrange hgzero b p :=
  EmbeddingRadius.sphereMinimum_lt_sphereMinimum
    (OpenEmbeddingFamily.comparisonFamily g h hg hrange hgzero p)
    (OpenEmbeddingFamily.isOpenEmbedding_comparison g h hg hrange hh p)
    (OpenEmbeddingFamily.comparison_zero g h hg hrange hgzero hhzero p) (ha p) (hab p)

/-- The original g-disk of the forward radius lies in the original h-disk.
This proves both g(D_alpha) subset h(D_a) and g(D_beta) subset h(D_b). -/
theorem image_forwardRadius_subset_image (r : C(P, ℝ)) (hr : ∀ p, 0 ≤ r p) (p : P) :
    g p '' closedBall (0 : E) (forwardRadius g h hg hrange hgzero r p) ⊆
      h p '' closedBall (0 : E) (r p) := by
  rintro y ⟨x, hx, rfl⟩
  obtain ⟨z, hz, hzx⟩ :=
    (OpenEmbeddingFamily.comparisonInradius_isGreatest g h hg hrange hgzero
      hh hhzero r hr p).1 hx
  exact ⟨z, hz, (OpenEmbeddingFamily.apply_comparison g h hg hrange p z).symm.trans
    (congrArg (g p) hzx)⟩

omit hh hhzero in
/-- An actual original disk-image containment bounds the forward radius.
In particular h(D_b) subset g(D_c) yields beta <= c, with weak inequality. -/
theorem forwardRadius_le_of_disk_image_subset (r : C(P, ℝ))
    (hr : ∀ p, 0 ≤ r p) (p : P) (c : ℝ)
    (hsub : h p '' closedBall (0 : E) (r p) ⊆ g p '' closedBall (0 : E) c) :
    forwardRadius g h hg hrange hgzero r p ≤ c := by
  obtain ⟨u, hu, hmin⟩ := EmbeddingRadius.sphereMinimum_attained
    (OpenEmbeddingFamily.comparisonFamily g h hg hrange hgzero p) (r p)
  have hscaled : r p • u ∈ closedBall (0 : E) (r p) :=
    LocalComparisonRadius.scaledUnitSphere_mem_closedBall (r p) (hr p) ⟨u, hu⟩
  obtain ⟨x, hx, hgx⟩ := hsub ⟨r p • u, hscaled, rfl⟩
  have hkx : OpenEmbeddingFamily.comparison g h hg hrange p (r p • u) = x :=
    (hg p).injective
      ((OpenEmbeddingFamily.apply_comparison g h hg hrange p (r p • u)).trans hgx.symm)
  rw [forwardRadius_apply, hmin]
  change ‖OpenEmbeddingFamily.comparison g h hg hrange p (r p • u)‖ ≤ c
  rw [hkx]
  simpa only [mem_closedBall, dist_zero_right] using hx

/-- The exact alpha/beta chain required by the second supported radial map.
The original assumptions force c positive; a separate positivity premise on
c is therefore unnecessary for this conclusion. -/
theorem forward_radii_bounds (a b c d : C(P, ℝ))
    (ha : ∀ p, 0 ≤ a p) (hab : ∀ p, a p < b p) (hcd : ∀ p, c p < d p)
    (hsub : ∀ p, h p '' closedBall (0 : E) (b p) ⊆
      g p '' closedBall (0 : E) (c p)) (p : P) :
    0 ≤ forwardRadius g h hg hrange hgzero a p ∧
    forwardRadius g h hg hrange hgzero a p < forwardRadius g h hg hrange hgzero b p ∧
    forwardRadius g h hg hrange hgzero b p ≤ c p ∧ c p < d p :=
  ⟨forwardRadius_nonneg g h hg hrange hgzero a p,
    forwardRadius_lt g h hg hrange hgzero hh hhzero a b ha hab p,
    forwardRadius_le_of_disk_image_subset g h hg hrange hgzero b
      (fun q => (ha q).trans (hab q).le) p (c p) (hsub p), hcd p⟩

/-- Only this proved disk-local inclusion is used to form the reverse inverse.
There is no claim that the whole range of g lies in the range of h. -/
theorem reverse_disk_domain (a : C(P, ℝ)) (ha : ∀ p, 0 ≤ a p) (p : P) :
    g p '' closedBall (0 : E) (forwardRadius g h hg hrange hgzero a p) ⊆ range (h p) :=
  (image_forwardRadius_subset_image g h hg hrange hgzero hh hhzero a ha p).trans
    (image_subset_range _ _)

/-- Gamma is the actual disk-local minimum for h^{-1}g on D_alpha, bundled
with its proved continuity on the original parameter space. -/
@[expose] def reverseRadius (a : C(P, ℝ)) (ha : ∀ p, 0 ≤ a p) : C(P, ℝ) :=
  ⟨LocalComparisonRadius.boundaryMinimum h g hh
      (forwardRadius g h hg hrange hgzero a)
      (forwardRadius_nonneg g h hg hrange hgzero a)
      (reverse_disk_domain g h hg hrange hgzero hh hhzero a ha),
    LocalComparisonRadius.continuous_boundaryMinimum h g hh
      (forwardRadius g h hg hrange hgzero a)
      (forwardRadius_nonneg g h hg hrange hgzero a)
      (reverse_disk_domain g h hg hrange hgzero hh hhzero a ha) hhzero⟩

/-- The bundle retains the literal reverse disk-local boundary minimum. -/
theorem reverseRadius_apply (a : C(P, ℝ)) (ha : ∀ p, 0 ≤ a p) (p : P) :
    reverseRadius g h hg hrange hgzero hh hhzero a ha p =
      LocalComparisonRadius.boundaryMinimum h g hh
        (forwardRadius g h hg hrange hgzero a)
        (forwardRadius_nonneg g h hg hrange hgzero a)
        (reverse_disk_domain g h hg hrange hgzero hh hhzero a ha) p := rfl

theorem reverseRadius_nonneg (a : C(P, ℝ)) (ha : ∀ p, 0 ≤ a p) (p : P) :
    0 ≤ reverseRadius g h hg hrange hgzero hh hhzero a ha p :=
  LocalComparisonRadius.boundaryMinimum_nonneg h g hh
    (forwardRadius g h hg hrange hgzero a)
    (forwardRadius_nonneg g h hg hrange hgzero a)
    (reverse_disk_domain g h hg hrange hgzero hh hhzero a ha) p

/-- The already proved original containment g(D_alpha) subset h(D_a) gives
gamma <= a. The inequality is weak, including equal original embeddings. -/
theorem reverseRadius_le_source (a : C(P, ℝ)) (ha : ∀ p, 0 ≤ a p) (p : P) :
    reverseRadius g h hg hrange hgzero hh hhzero a ha p ≤ a p :=
  LocalComparisonRadius.boundaryMinimum_le_of_image_subset_image_closedBall h g hh
    (forwardRadius g h hg hrange hgzero a)
    (forwardRadius_nonneg g h hg hrange hgzero a)
    (reverse_disk_domain g h hg hrange hgzero hh hhzero a ha) p (a p)
    (image_forwardRadius_subset_image g h hg hrange hgzero hh hhzero a ha p)

theorem reverseRadius_pos (a : C(P, ℝ)) (ha : ∀ p, 0 ≤ a p)
    (p : P) (hp : 0 < a p) :
    0 < reverseRadius g h hg hrange hgzero hh hhzero a ha p :=
  LocalComparisonRadius.boundaryMinimum_pos h g hh
    (forwardRadius g h hg hrange hgzero a)
    (forwardRadius_nonneg g h hg hrange hgzero a)
    (reverse_disk_domain g h hg hrange hgzero hh hhzero a ha) hhzero hg hgzero p
    (forwardRadius_pos g h hg hrange hgzero hh hhzero a p hp)

/-- Gamma and a vanish together, giving the literal common-zero shrink domain. -/
theorem reverseRadius_eq_zero_iff (a : C(P, ℝ)) (ha : ∀ p, 0 ≤ a p) (p : P) :
    reverseRadius g h hg hrange hgzero hh hhzero a ha p = 0 ↔ a p = 0 := by
  constructor
  · intro hz
    by_contra hp
    exact (reverseRadius_pos g h hg hrange hgzero hh hhzero a ha p
      (lt_of_le_of_ne (ha p) (fun hzero => hp hzero.symm))).ne' hz
  · intro hp
    exact LocalComparisonRadius.boundaryMinimum_eq_zero h g hh
      (forwardRadius g h hg hrange hgzero a)
      (forwardRadius_nonneg g h hg hrange hgzero a)
      (reverse_disk_domain g h hg hrange hgzero hh hhzero a ha) hhzero hgzero p
      ((forwardRadius_eq_zero_iff g h hg hrange hgzero hh hhzero a ha p).mpr hp)

/-- The actual original reverse disk inclusion used by the auxiliary shrink. -/
theorem image_reverseRadius_subset_image_forwardRadius
    (a : C(P, ℝ)) (ha : ∀ p, 0 ≤ a p) (p : P) :
    h p '' closedBall (0 : E) (reverseRadius g h hg hrange hgzero hh hhzero a ha p) ⊆
      g p '' closedBall (0 : E) (forwardRadius g h hg hrange hgzero a p) := by
  rintro y ⟨x, hx, rfl⟩
  exact LocalComparisonRadius.closedBall_boundaryMinimum_subset_preimage_image_closedBall
    h g hh (forwardRadius g h hg hrange hgzero a)
    (forwardRadius_nonneg g h hg hrange hgzero a)
    (reverse_disk_domain g h hg hrange hgzero hh hhzero a ha) hhzero hg hgzero p hx

/-- The actual continuously varying radii (a,gamma,b) belong to the original
common-zero shrink subtype, including a=gamma=0 and gamma=a. -/
@[expose] def shrinkParameters (a b : C(P, ℝ)) (ha : ∀ p, 0 ≤ a p)
    (hab : ∀ p, a p < b p) : C(P, DegenerateRadialShrink.Parameters) :=
  ⟨fun p => ⟨(a p, reverseRadius g h hg hrange hgzero hh hhzero a ha p, b p),
      reverseRadius_nonneg g h hg hrange hgzero hh hhzero a ha p,
      reverseRadius_le_source g h hg hrange hgzero hh hhzero a ha p,
      hab p, reverseRadius_eq_zero_iff g h hg hrange hgzero hh hhzero a ha p⟩,
    (a.continuous.prodMk
      ((reverseRadius g h hg hrange hgzero hh hhzero a ha).continuous.prodMk
        b.continuous)).subtype_mk _⟩

theorem shrinkParameters_sourceRadius (a b : C(P, ℝ)) (ha : ∀ p, 0 ≤ a p)
    (hab : ∀ p, a p < b p) (p : P) :
    DegenerateRadialShrink.sourceRadius
      (shrinkParameters g h hg hrange hgzero hh hhzero a b ha hab p) = a p := rfl

theorem shrinkParameters_targetRadius (a b : C(P, ℝ)) (ha : ∀ p, 0 ≤ a p)
    (hab : ∀ p, a p < b p) (p : P) :
    DegenerateRadialShrink.targetRadius
      (shrinkParameters g h hg hrange hgzero hh hhzero a b ha hab p) =
      reverseRadius g h hg hrange hgzero hh hhzero a ha p := rfl

theorem shrinkParameters_outerRadius (a b : C(P, ℝ)) (ha : ∀ p, 0 ≤ a p)
    (hab : ∀ p, a p < b p) (p : P) :
    DegenerateRadialShrink.outerRadius
      (shrinkParameters g h hg hrange hgzero hh hhzero a b ha hab p) = b p := rfl

end Smoothability.KisterEngulfingRadii
