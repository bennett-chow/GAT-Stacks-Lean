/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.OpenEmbeddingCompactControl
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.UniformSpace.CompactConvergence

/-! # Joint inverse coordinates on the actual incidence space

The incidence space is the literal subset of the original parameter-by-model
product consisting of points in the corresponding embedding image. Its inverse
coordinate comes from that embedding's actual homeomorphism onto its range.

Compact-open continuity supplies uniform control on compact balls. Compact
image stability then places nearby target points in a common controlled image,
and compact inverse-coordinate control proves continuity of their preimages.
The model itself is not assumed compact, and no common-image or inverse-family
continuity hypothesis is supplied.
-/

public section
noncomputable section

open Set Topology Metric Filter

namespace Smoothability.OpenEmbeddingFamily

section Incidence

variable {P E : Type*} [TopologicalSpace P] [TopologicalSpace E]

/-- The actual incidence subset of the original product: the target coordinate
belongs to the image of the embedding indexed by the parameter coordinate. -/
@[expose] def incidence (f : P → C(E, E)) : Set (P × E) :=
  {z | z.2 ∈ range (f z.1)}

/-- The unique original preimage, obtained from the actual embedding-range
homeomorphism. This function is defined only on the literal incidence space. -/
@[expose] def inverseCoordinate (f : P → C(E, E))
    (hf : ∀ p, IsOpenEmbedding (f p)) (z : incidence f) : E :=
  (hf z.val.1).isEmbedding.toHomeomorph.symm ⟨z.val.2, z.property⟩

omit [TopologicalSpace P] in
/-- Applying the original family map to its inverse coordinate gives the
original target coordinate, with no extension outside the actual image. -/
theorem apply_inverseCoordinate (f : P → C(E, E))
    (hf : ∀ p, IsOpenEmbedding (f p)) (z : incidence f) :
    f z.val.1 (inverseCoordinate f hf z) = z.val.2 := by
  exact congrArg Subtype.val
    ((hf z.val.1).isEmbedding.toHomeomorph.apply_symm_apply ⟨z.val.2, z.property⟩)

omit [TopologicalSpace P] in
/-- The inverse coordinate recovers an arbitrary original point of the model. -/
theorem inverseCoordinate_apply (f : P → C(E, E))
    (hf : ∀ p, IsOpenEmbedding (f p)) (p : P) (x : E) :
    inverseCoordinate f hf ⟨(p, f p x), ⟨x, rfl⟩⟩ = x := by
  apply (hf p).injective
  exact apply_inverseCoordinate f hf ⟨(p, f p x), ⟨x, rfl⟩⟩

end Incidence

section Continuity

variable {P E : Type*} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- For a continuous family in the ORIGINAL compact-open topology, inverse
coordinates are jointly continuous on the actual incidence space. All maps
fix the original origin. No compactness or nonzero dimension of E is assumed. -/
theorem continuous_inverseCoordinate (f : P → C(E, E))
    (hf : ∀ p, IsOpenEmbedding (f p)) (hcont : Continuous f)
    (hzero : ∀ p, f p 0 = 0) : Continuous (inverseCoordinate f hf) := by
  apply continuous_iff_continuousAt.mpr
  intro z₀
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  let p₀ : P := z₀.val.1
  let x₀ : E := inverseCoordinate f hf z₀
  let r : ℝ := ‖x₀‖ + 1
  let R : ℝ := r + 1
  have hr : 0 ≤ r := add_nonneg (norm_nonneg x₀) zero_le_one
  have hrR : r < R := lt_add_one r
  have hx₀ : x₀ ∈ ball (0 : E) r := by
    simpa only [mem_ball, dist_zero_right, r] using lt_add_one ‖x₀‖
  have heps : 0 < ε / 2 := half_pos hε
  obtain ⟨δ, hδ, hcontrol⟩ := exists_pos_image_subset_and_inverse_control
    (f p₀) (hf p₀) (hzero p₀) r R hr hrR heps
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
  let V : Set E := (f p₀) '' (ball (0 : E) r ∩ ball x₀ (ε / 2))
  have hVopen : IsOpen V := (hf p₀).isOpenMap _ (isOpen_ball.inter isOpen_ball)
  have hVmem : z₀.val.2 ∈ V :=
    ⟨x₀, ⟨hx₀, mem_ball_self heps⟩, apply_inverseCoordinate f hf z₀⟩
  have hparameter : ∀ᶠ z : incidence f in 𝓝 z₀,
      ∀ x ∈ closedBall (0 : E) R, dist (f z.val.1 x) (f p₀ x) < δ :=
    ((continuous_fst.comp continuous_subtype_val).continuousAt :
      ContinuousAt (fun z : incidence f => z.val.1) z₀).eventually hnear
  have htarget : ∀ᶠ z : incidence f in 𝓝 z₀, z.val.2 ∈ V :=
    ((continuous_snd.comp continuous_subtype_val).continuousAt :
      ContinuousAt (fun z : incidence f => z.val.2) z₀).eventually
        (hVopen.mem_nhds hVmem)
  filter_upwards [hparameter, htarget] with z hzclose hzV
  obtain ⟨x, hx, hximage⟩ := hzV
  have hxcompact : x ∈ closedBall (0 : E) r := ball_subset_closedBall hx.1
  obtain ⟨himage, hinverse⟩ := hcontrol (f z.val.1) (hf z.val.1) (hzero z.val.1) hzclose
  obtain ⟨y, hy, hyimage⟩ := himage ⟨x, hxcompact, rfl⟩
  have hyinverse : y = inverseCoordinate f hf z :=
    (hf z.val.1).injective
      (hyimage.trans (hximage.trans (apply_inverseCoordinate f hf z).symm))
  have hdist : dist (inverseCoordinate f hf z) x < ε / 2 := by
    rw [← hyinverse]
    exact hinverse x hxcompact y (ball_subset_closedBall hy) hyimage
  calc
    dist (inverseCoordinate f hf z) (inverseCoordinate f hf z₀) =
        dist (inverseCoordinate f hf z) x₀ := rfl
    _ ≤ dist (inverseCoordinate f hf z) x + dist x x₀ := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hdist (mem_ball.mp hx.2)
    _ = ε := add_halves ε

/-- Genuine joint forward evaluation is an equivalent sufficient input for
inverse-coordinate continuity; compact-open continuity is derived by currying. -/
theorem continuous_inverseCoordinate_of_joint (f : P → C(E, E))
    (hf : ∀ p, IsOpenEmbedding (f p))
    (hjoint : Continuous fun z : P × E => f z.1 z.2)
    (hzero : ∀ p, f p 0 = 0) : Continuous (inverseCoordinate f hf) :=
  continuous_inverseCoordinate f hf
    (ContinuousMap.continuous_of_continuous_uncurry f hjoint) hzero

/-- The proved continuous inverse coordinate as an actual bundled map from
the original incidence subspace to the original model. -/
@[expose] def inverseMap (f : P → C(E, E))
    (hf : ∀ p, IsOpenEmbedding (f p)) (hcont : Continuous f)
    (hzero : ∀ p, f p 0 = 0) : C(incidence f, E) :=
  ⟨inverseCoordinate f hf, continuous_inverseCoordinate f hf hcont hzero⟩

end Continuity

end Smoothability.OpenEmbeddingFamily
