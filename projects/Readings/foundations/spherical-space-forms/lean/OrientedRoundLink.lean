/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Topology.Manifold.SphereIsometryOrientation
import DifferentialGeometry.Geometry.Metric.LinearAlgebra.OrthogonalFixedVector
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic

/-!
# An oriented round surface has no nontrivial spherical quotient

We test the outward frame of the actual round two-sphere and then use the
fixed-vector determinant identity for an orthogonal map in odd dimension.
-/

noncomputable section

open Bundle Manifold Metric Module
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry

namespace RicciFlow.OrientedRoundLink

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev S2 := sphere (0 : E3) 1

private instance : Fact (finrank ℝ E3 = 2 + 1) := ⟨by simp [E3]⟩

private theorem sphereOutwardDeterminant_eq_basisFunDet
    (y : S2) (c : Basis (Fin 2) ℝ (TangentSpace (𝓡 2) y)) :
    sphereOutwardDeterminant 2 y c =
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis).det
        (fun j => Fin.cases (motive := fun _ => E3) (y : E3)
          (fun k => dIncl (n := 2) y (c k)) j) := by
  rw [Module.Basis.det_apply]
  rfl

/-- The determinant of the outward three-frame is multiplied by the determinant
of the ambient orthogonal map giving the actual diffeomorphism of the two-sphere. -/
theorem outward_frame_det
    (e : E3 ≃ₗᵢ[ℝ] E3) (x : S2)
    (b : Basis (Fin 2) ℝ (TangentSpace (𝓡 2) x)) :
    sphereOutwardDeterminant 2 (sphereDiffeo (n := 2) e x)
        (b.map (((sphereDiffeo (n := 2) e).mfderivToContinuousLinearEquiv
          (by simp) x).toLinearEquiv)) =
      LinearMap.det (e.toLinearEquiv : E3 →ₗ[ℝ] E3)
        * sphereOutwardDeterminant 2 x b := by
  have hv : (fun j => Fin.cases (motive := fun _ => E3)
        ((sphereDiffeo (n := 2) e x : S2) : E3)
        (fun k => dIncl (n := 2) (sphereDiffeo (n := 2) e x)
          ((b.map (((sphereDiffeo (n := 2) e).mfderivToContinuousLinearEquiv
            (by simp) x).toLinearEquiv)) k)) j) =
      (e.toLinearEquiv : E3 →ₗ[ℝ] E3) ∘
        (fun j => Fin.cases (motive := fun _ => E3) (x : E3)
          (fun k => dIncl (n := 2) x (b k)) j) := by
    funext j
    induction j using Fin.cases with
    | zero =>
      simp only [Function.comp_apply, Fin.cases_zero, sphereDiffeo_coe]
      rfl
    | succ k =>
      simp only [Function.comp_apply, Fin.cases_succ, Module.Basis.map_apply,
        ContinuousLinearEquiv.coe_toLinearEquiv]
      exact mfderiv_incl_sphereDiffeo (n := 2) e x (b k)
  rw [sphereOutwardDeterminant_eq_basisFunDet (sphereDiffeo (n := 2) e x) _,
    sphereOutwardDeterminant_eq_basisFunDet x b, hv, Module.Basis.det_comp]

/-- An orthogonal isometry inducing an orientation-preserving map on the actual
outward-oriented round two-sphere fixes a point of that sphere. -/
theorem oriented_isometry_has_fixed_point (e : E3 ≃ₗᵢ[ℝ] E3)
    (ho : (sphereDiffeo (n := 2) e).preservesOrientation
      (sphereOrientation 2 (by decide)) (sphereOrientation 2 (by decide))) :
    ∃ x : S2, sphereDiffeo (n := 2) e x = x := by
  obtain ⟨v, hv⟩ := (NormedSpace.sphere_nonempty (x := (0 : E3)) (r := 1)).mpr zero_le_one
  let x : S2 := ⟨v, hv⟩
  let o := sphereOrientation 2 (by decide)
  let L := ((sphereDiffeo (n := 2) e).mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
  have hcard : Fintype.card (Fin 2) = finrank ℝ (TangentSpace (𝓡 2) x) := by
    change Fintype.card (Fin 2) = finrank ℝ (EuclideanSpace ℝ (Fin 2))
    simp
  let b := (o.orientation x).someBasis hcard
  have hb : b.orientation = o.orientation x := Orientation.someBasis_orientation _ hcard
  have hmap : (b.map L).orientation = o.orientation (sphereDiffeo (n := 2) e x) := by
    rw [Basis.orientation_map, hb]
    exact ho x
  have hpos := (sphereOrientation_characterization 2 (by decide) x b).mp hb
  have hmpos :=
    (sphereOrientation_characterization 2 (by decide) _ (b.map L)).mp hmap
  rw [outward_frame_det] at hmpos
  have hdetpos : 0 < e.toLinearMap.det := pos_of_mul_pos_left hmpos hpos.le
  obtain ⟨w, hw, hew⟩ := exists_unit_fixed_vector_of_det_ne e (by
    rw [show finrank ℝ E3 = 3 by simp [E3]]
    norm_num
    linarith)
  refine ⟨⟨w, mem_sphere_zero_iff_norm.mpr hw⟩, Subtype.ext ?_⟩
  exact hew

/-- A free action by outward-orientation-preserving orthogonal maps on the
round two-sphere has trivial deck group. Freeness is stated on sphere points. -/
theorem oriented_free_action_trivial {Γ : Type*} [Group Γ]
    (ρ : Γ →* E3 ≃ₗᵢ[ℝ] E3)
    (ho : ∀ γ, (sphereDiffeo (n := 2) (ρ γ)).preservesOrientation
        (sphereOrientation 2 (by decide)) (sphereOrientation 2 (by decide)))
    (hf : ∀ γ ≠ 1, ∀ x : S2, sphereDiffeo (n := 2) (ρ γ) x ≠ x) :
    ∀ γ : Γ, γ = 1 := by
  intro γ
  by_contra hγ
  obtain ⟨x, hx⟩ := oriented_isometry_has_fixed_point (ρ γ) (ho γ)
  exact hf γ hγ x hx

/-- The half-turn about the polar axis fixes its unit pole and reverses both
coordinate directions in its tangent plane. The antipode reverses all three. -/
theorem pictured_pole_frames :
    let e₁ : E3 := EuclideanSpace.single (0 : Fin 3) 1
    let e₂ : E3 := EuclideanSpace.single (1 : Fin 3) 1
    let N : E3 := EuclideanSpace.single (2 : Fin 3) 1
    let A := (ℝ ∙ N).reflection
    A N = N ∧ A e₁ = -e₁ ∧ A e₂ = -e₂ ∧
      (LinearIsometryEquiv.neg ℝ : E3 ≃ₗᵢ[ℝ] E3) N = -N ∧
      (LinearIsometryEquiv.neg ℝ : E3 ≃ₗᵢ[ℝ] E3) e₁ = -e₁ ∧
      (LinearIsometryEquiv.neg ℝ : E3 ≃ₗᵢ[ℝ] E3) e₂ = -e₂ := by
  dsimp only
  refine ⟨Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self _),
    ?_, ?_, rfl, rfl, rfl⟩
  all_goals
    apply Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, EuclideanSpace.inner_single_left]
    norm_num [PiLp.single_apply]

/-- Unlike the half-turn shown in the book, the antipodal sphere isometry has
no fixed point and cannot preserve this outward orientation on the two-sphere. -/
theorem antipodal_is_free_and_reverses_orientation :
    (∀ x : S2, sphereDiffeo (n := 2) (LinearIsometryEquiv.neg ℝ) x ≠ x) ∧
    ¬(sphereDiffeo (n := 2) (LinearIsometryEquiv.neg ℝ : E3 ≃ₗᵢ[ℝ] E3)).preservesOrientation
      (sphereOrientation 2 (by decide)) (sphereOrientation 2 (by decide)) := by
  have hf (x : S2) : sphereDiffeo (n := 2) (LinearIsometryEquiv.neg ℝ) x ≠ x := by
    intro h
    have hneg : -(x : E3) = x := congrArg Subtype.val h
    have hs : (2 : ℝ) • (x : E3) = 0 := by
      rw [two_smul]
      calc
        _ = -(x : E3) + x := congrArg (· + (x : E3)) hneg.symm
        _ = 0 := neg_add_cancel _
    have hz : (x : E3) = 0 := (smul_eq_zero.mp hs).resolve_left (by norm_num)
    have hn := mem_sphere_zero_iff_norm.mp x.property
    simp [hz] at hn
  exact ⟨hf, fun ho => by
    obtain ⟨x, hx⟩ := oriented_isometry_has_fixed_point _ ho
    exact hf x hx⟩

end RicciFlow.OrientedRoundLink
