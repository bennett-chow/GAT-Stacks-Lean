/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.EuclideanCone.LineProduct
import RicciFlow.Geometry.Metric.EuclideanCone.Compact

/-! The transverse hyperplane through a cone tip is the cone on a closed subset of the link. -/

noncomputable section

open Metric Set WithLp
open scoped NNReal

namespace Metric.ConeDilations

variable {X : Type*} [MetricSpace X] {p : X}

theorem axialCoordinate_dilate (P : ConeDilations p) (q : X) {c : ℝ} (hc : 0 < c) (x : X) :
    axialCoordinate p q (P.dilate c hc x) = c * axialCoordinate p q x := by
  simp only [axialCoordinate, P.dist_sq, dist_self, dist_comm q p]
  ring

end Metric.ConeDilations

namespace Metric.EuclideanCone

open ConeDilations

variable {Z : Type*} [MetricSpace Z]

private def unitRay (z : Z) : EuclideanCone Z := ray ⟨1, (zero_lt_one : (0 : ℝ) < 1)⟩ z

/-- Directions orthogonal to the vertex-to-q direction, measured by the cosine law. -/
def equator (q : EuclideanCone Z) : Set Z :=
  {z | axialCoordinate vertex q (unitRay z) = 0}

theorem isClosed_equator (q : EuclideanCone Z) : IsClosed (equator q) := by
  have hu : Continuous (unitRay (Z := Z)) := by
    have h : Continuous (fun z : Z => ((1 : ℝ≥0), z)) := continuous_const.prodMk continuous_id
    have hh := continuous_polar.comp h
    apply hh.congr
    intro z
    exact ofPolar_pos (zero_lt_one : (0 : ℝ) < 1) z
  exact (isClosed_transverseSet vertex q).preimage hu

instance [CompactSpace Z] (q : EuclideanCone Z) : CompactSpace (equator q) :=
  isCompact_iff_compactSpace.mp (isClosed_equator q).isCompact

private theorem mem_transverse_ray_iff (q : EuclideanCone Z) (r : Ioi (0 : ℝ)) (z : Z) :
    ray r z ∈ transverseSet vertex q ↔ z ∈ equator q := by
  have h := axialCoordinate_dilate (coneDilations (Y := Z)) q r.property (unitRay z)
  have hd : coneDilations.dilate r.val r.property (unitRay z) = ray r z := by
    simp [coneDilations, unitRay, dilate]
  rw [hd] at h
  change axialCoordinate vertex q (ray r z) = 0 ↔ axialCoordinate vertex q (unitRay z) = 0
  rw [h, mul_eq_zero, or_iff_right r.property.ne']

private def includeSubcone (S : Set Z) : EuclideanCone S → EuclideanCone Z
  | vertex => vertex
  | ray r z => ray r z.val

private theorem isometry_includeSubcone (S : Set Z) : Isometry (includeSubcone S) := by
  apply Isometry.of_dist_eq
  intro x y
  cases x <;> cases y <;> rfl

/-- The intrinsic transverse factor with its ambient metric is a genuine Euclidean cone. -/
def equatorConeIsometry (q : EuclideanCone Z) :
    EuclideanCone (equator q) ≃ᵢ transverseSet vertex q := by
  let F := includeSubcone (equator q)
  have hf (x : EuclideanCone (equator q)) : F x ∈ transverseSet vertex q := by
    cases x with
    | vertex => exact axialCoordinate_left _ _
    | ray r z => exact (mem_transverse_ray_iff q r z.val).mpr z.property
  let f := fun x => (⟨F x, hf x⟩ : transverseSet vertex q)
  have hi : Isometry f := fun x y => isometry_includeSubcone (equator q) x y
  have hs : Function.Surjective f := by
    rintro ⟨x, hx⟩
    cases x with
    | vertex => exact ⟨vertex, rfl⟩
    | ray r z => exact ⟨ray r ⟨z, (mem_transverse_ray_iff q r z).mp hx⟩, rfl⟩
  exact ⟨Equiv.ofBijective f ⟨hi.injective, hs⟩, hi⟩

/-- If another point is also a cone tip, the transverse factor in the line splitting
is the cone on the metric equator of the original link. -/
def lineConeIsometry {q : EuclideanCone Z} (Q : ConeDilations q) (hq : vertex ≠ q) :
    WithLp 2 (ℝ × EuclideanCone (equator q)) ≃ᵢ EuclideanCone Z :=
  (IsometryEquiv.withLpProdCongr 2 (IsometryEquiv.refl _) (equatorConeIsometry q)).trans
    (lineProductIsometry coneDilations Q hq)

theorem lineConeIsometry_origin {q : EuclideanCone Z} (Q : ConeDilations q) (hq : vertex ≠ q) :
    lineConeIsometry Q hq (toLp 2 (0, vertex)) = vertex := by
  change translate coneDilations Q (0 / dist vertex q) vertex = vertex
  rw [zero_div, translate_zero]

end Metric.EuclideanCone
