/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.OpenEmbeddingFamilyInverse

/-! # The actual open incidence space of a family of open embeddings

Compact image stability gives an actual product neighborhood in the incidence
subset around every one of its points. The original joint map then gives a
homeomorphism from the parameter-by-model product onto that literal open
subset, using the previously proved jointly continuous inverse coordinate.

The family has the original compact-open topology and consists of actual
origin-fixing open embeddings of the same finite-dimensional real normed
model. The parameter space has only its original topology. No common-image,
inverse-continuity, surjectivity, positive-rank or compact-model premise is
supplied.
-/

public section
noncomputable section

open Set TopologicalSpace Topology Metric Filter

namespace Smoothability.OpenEmbeddingFamily

section Range

variable {P E : Type*} [TopologicalSpace E]

/-- The image of the original joint map is precisely the literal incidence
subset, independently of any embedding or continuity hypothesis on the family. -/
theorem range_jointMap (f : P → C(E, E)) :
    range (fun z : P × E => (z.1, f z.1 z.2)) = incidence f := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w.2, rfl⟩
  · intro hz
    change z.2 ∈ range (f z.1) at hz
    obtain ⟨x, hx⟩ := hz
    exact ⟨(z.1, x), Prod.ext rfl hx⟩

end Range

section FiniteDimensional

variable {P E : Type*} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The actual incidence is open in the ORIGINAL product topology. Uniform
compact control produces an open parameter neighborhood whose images all
contain an actual open image neighborhood of the given target point. -/
theorem isOpen_incidence (f : P → C(E, E))
    (hf : ∀ p, IsOpenEmbedding (f p)) (hcont : Continuous f)
    (hzero : ∀ p, f p 0 = 0) : IsOpen (incidence f) := by
  apply isOpen_prod_iff.mpr
  intro p₀ y₀ hy₀
  change y₀ ∈ range (f p₀) at hy₀
  obtain ⟨x₀, hximage⟩ := hy₀
  let r : ℝ := ‖x₀‖ + 1
  let R : ℝ := r + 1
  have hr : 0 ≤ r := add_nonneg (norm_nonneg x₀) zero_le_one
  have hrR : r < R := lt_add_one r
  have hx₀ : x₀ ∈ ball (0 : E) r := by
    simpa only [mem_ball, dist_zero_right, r] using lt_add_one ‖x₀‖
  obtain ⟨δ, hδ, hstable⟩ := exists_pos_image_closedBall_subset_image_ball
    (f p₀) (hf p₀) (hzero p₀) r R hr hrR
  have huniform : TendstoUniformlyOn (fun p x => f p x) (f p₀) (𝓝 p₀)
      (closedBall (0 : E) R) :=
    (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
      (hcont.continuousAt : ContinuousAt f p₀))
        (closedBall (0 : E) R) (isCompact_closedBall (0 : E) R)
  have hnear : ∀ᶠ p in 𝓝 p₀, ∀ x ∈ closedBall (0 : E) R,
      dist (f p x) (f p₀ x) < δ := by
    filter_upwards [huniform {q : E × E | dist q.1 q.2 < δ}
      (Metric.dist_mem_uniformity hδ)] with p hp
    intro x hx
    simpa only [mem_ofPred_eq, dist_comm] using hp x hx
  obtain ⟨U, hUsub, hUopen, hp₀⟩ := mem_nhds_iff.mp hnear
  let V : Set E := (f p₀) '' ball (0 : E) r
  have hVopen : IsOpen V := (hf p₀).isOpenMap _ isOpen_ball
  have hy₀V : y₀ ∈ V := ⟨x₀, hx₀, hximage⟩
  refine ⟨U, V, hUopen, hVopen, hp₀, hy₀V, ?_⟩
  intro z hz
  obtain ⟨x, hx, hximage⟩ := hz.2
  have hsubset := hstable (f z.1) (hf z.1) (hzero z.1) (hUsub hz.1)
  obtain ⟨y, _, hyimage⟩ := hsubset ⟨x, ball_subset_closedBall hx, rfl⟩
  change z.2 ∈ range (f z.1)
  exact ⟨y, hyimage.trans hximage⟩

/-- The actual joint map is a homeomorphism from the original product onto
the literal incidence subspace. Its inverse uses the original unique preimage. -/
@[expose] def incidenceHomeomorph (f : P → C(E, E))
    (hf : ∀ p, IsOpenEmbedding (f p)) (hcont : Continuous f)
    (hzero : ∀ p, f p 0 = 0) : P × E ≃ₜ incidence f where
  toFun z := ⟨(z.1, f z.1 z.2), ⟨z.2, rfl⟩⟩
  invFun z := (z.val.1, inverseCoordinate f hf z)
  left_inv z := Prod.ext rfl (inverseCoordinate_apply f hf z.1 z.2)
  right_inv z := Subtype.ext (Prod.ext rfl (apply_inverseCoordinate f hf z))
  continuous_toFun := by
    have heval : Continuous fun z : P × E => f z.1 z.2 :=
      ContinuousMap.continuous_uncurry_of_continuous (⟨f, hcont⟩ : C(P, C(E, E)))
    exact (continuous_fst.prodMk heval).subtype_mk _
  continuous_invFun :=
    (continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_inverseCoordinate f hf hcont hzero)

/-- The homeomorphism retains both original coordinates of the joint map. -/
theorem incidenceHomeomorph_apply_val (f : P → C(E, E))
    (hf : ∀ p, IsOpenEmbedding (f p)) (hcont : Continuous f)
    (hzero : ∀ p, f p 0 = 0) (z : P × E) :
    (incidenceHomeomorph f hf hcont hzero z).val = (z.1, f z.1 z.2) := rfl

/-- The inverse keeps the same original parameter and uses its actual inverse coordinate. -/
theorem incidenceHomeomorph_symm_apply (f : P → C(E, E))
    (hf : ∀ p, IsOpenEmbedding (f p)) (hcont : Continuous f)
    (hzero : ∀ p, f p 0 = 0) (z : incidence f) :
    (incidenceHomeomorph f hf hcont hzero).symm z =
      (z.val.1, inverseCoordinate f hf z) := rfl

/-- The original joint map is an open embedding of the original product into
itself. Its actual image is the proved open incidence subset. -/
theorem isOpenEmbedding_jointMap (f : P → C(E, E))
    (hf : ∀ p, IsOpenEmbedding (f p)) (hcont : Continuous f)
    (hzero : ∀ p, f p 0 = 0) :
    IsOpenEmbedding (fun z : P × E => (z.1, f z.1 z.2)) :=
  (isOpen_incidence f hf hcont hzero).isOpenEmbedding_subtypeVal.comp
    (incidenceHomeomorph f hf hcont hzero).isOpenEmbedding

end FiniteDimensional

end Smoothability.OpenEmbeddingFamily
