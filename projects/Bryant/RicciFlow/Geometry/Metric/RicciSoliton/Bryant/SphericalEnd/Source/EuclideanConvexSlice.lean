/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.MetricSpace.LengthSpaceSegments
import Mathlib.Analysis.Convex.StrictConvexBetween

/-! # Closed convex images of complete length spaces in Euclidean space -/
noncomputable section
open Metric Set Topology
namespace BryantBlueprint.SphericalEnd

/-- Every isometric embedding of a complete length space in a proper strictly
convex normed space has closed convex image. A minimizing ambient segment is
unique, so minimizing segments in the source trace out the entire straight line. -/
theorem convex_range_of_isometry_of_length {X E : Type*} [MetricSpace X] [CompleteSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [StrictConvexSpace ℝ E]
    (h : IsLengthSpace X) {e : X → E} (he : Isometry e) : Convex ℝ (range e) := by
  let : ProperSpace X := ⟨fun x r => he.isEmbedding.isCompact_iff.mpr
    ((isCompact_closedBall (e x) r).of_isClosed_subset
      (he.isClosedEmbedding.isClosedMap _ isClosed_closedBall)
      (by rintro _ ⟨y,hy,rfl⟩; simpa only [mem_closedBall,he.dist_eq] using hy))⟩
  rw [convex_iff_segment_subset]
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ z hz
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨s,hs,rfl⟩ := hz
  obtain ⟨γ,hx,hy,hγ⟩ := exists_arclength_segment_of_isLengthSpace h x y
  let d := dist x y
  have hd : 0 ≤ d := dist_nonneg
  have hsd : s*d ∈ Icc 0 d := ⟨mul_nonneg hs.1 hd,(mul_le_mul_of_nonneg_right hs.2 hd).trans_eq
    (one_mul d)⟩
  have h₁ := hγ 0 ⟨le_rfl,hd⟩ (s*d) hsd
  have h₂ := hγ (s*d) hsd d ⟨hd,le_rfl⟩
  rw [hx,zero_sub,abs_neg,abs_of_nonneg hsd.1] at h₁
  rw [hy,abs_of_nonpos (sub_nonpos.mpr hsd.2)] at h₂
  refine ⟨γ (s*d),eq_lineMap_of_dist_eq_mul_of_dist_eq_mul ?_ ?_⟩
  · rw [he.dist_eq,he.dist_eq,h₁]
  · rw [he.dist_eq,he.dist_eq,h₂]
    change -(s*d-d) = (1-s)*d
    ring

end BryantBlueprint.SphericalEnd
