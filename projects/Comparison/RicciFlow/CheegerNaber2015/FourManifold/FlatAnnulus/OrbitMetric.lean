/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.FlatAnnulus.Displacement
import Mathlib.Topology.MetricSpace.Closeds

/-! # The Euclidean quotient metric realized by finite orthogonal orbits -/

noncomputable section
open Set Metric TopologicalSpace
namespace DifferentialGeometry.FourManifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (Γ : Subgroup (E ≃ₗᵢ[ℝ] E)) [Fintype Γ]

/-- A point of Euclidean space modulo Γ, realized as its finite orbit with the
Hausdorff distance. The distance is the minimum over all choices of a lift. -/
def compactOrbit (x : E) : NonemptyCompacts E :=
  let f := fun A : Γ => A.val x
  ⟨⟨range f,(finite_range f).isCompact⟩,range_nonempty f⟩

abbrev euclideanOrbitSpace := ↥(range (compactOrbit Γ))

def orbitProjection (x : E) : euclideanOrbitSpace Γ := ⟨compactOrbit Γ x,mem_range_self x⟩

theorem orbitProjection_surjective : Function.Surjective (orbitProjection Γ) := by
  rintro ⟨_,x,rfl⟩
  exact ⟨x,rfl⟩

theorem compactOrbit_map (A : Γ) (x : E) : compactOrbit Γ (A.val x) = compactOrbit Γ x := by
  apply SetLike.ext
  intro y
  constructor
  · rintro ⟨B,rfl⟩
    exact ⟨B*A,rfl⟩
  · rintro ⟨B,rfl⟩
    refine ⟨B*A⁻¹,?_⟩
    change B.val (A.val.symm (A.val x)) = B.val x
    rw [A.val.symm_apply_apply]

theorem orbitProjection_map (A : Γ) (x : E) : orbitProjection Γ (A.val x) = orbitProjection Γ x :=
  Subtype.ext (compactOrbit_map Γ A x)

theorem dist_orbitProjection_le (x y : E) :
    dist (orbitProjection Γ x) (orbitProjection Γ y) ≤ dist x y := by
  change hausdorffDist (compactOrbit Γ x : Set E) (compactOrbit Γ y) ≤ _
  apply hausdorffDist_le_of_mem_dist dist_nonneg
  · rintro _ ⟨A,rfl⟩
    exact ⟨A.val y,⟨A,rfl⟩,(A.val.dist_map _ _).le⟩
  · rintro _ ⟨A,rfl⟩
    exact ⟨A.val x,⟨A,rfl⟩,(A.val.dist_map _ _).le.trans_eq (dist_comm _ _)⟩

theorem exists_dist_orbitProjection_eq (x y : E) :
    ∃ A : Γ, dist (orbitProjection Γ x) (orbitProjection Γ y) = dist x (A.val y) := by
  let O := compactOrbit Γ y
  obtain ⟨z,hz,he⟩ := O.isCompact.exists_infDist_eq_dist O.nonempty x
  obtain ⟨A,rfl⟩ := hz
  refine ⟨A,le_antisymm ?_ ?_⟩
  · rw [← orbitProjection_map Γ A y]
    exact dist_orbitProjection_le Γ _ _
  · rw [← he]
    exact infDist_le_hausdorffDist_of_mem (show x ∈ compactOrbit Γ x from ⟨1,rfl⟩)
      (edist_ne_top (compactOrbit Γ x) O)

theorem dist_to_orbit_origin (x : E) : dist (orbitProjection Γ x) (orbitProjection Γ 0) = ‖x‖ := by
  obtain ⟨A,hA⟩ := exists_dist_orbitProjection_eq Γ x 0
  simpa only [map_zero,dist_zero_right] using hA

end DifferentialGeometry.FourManifold
