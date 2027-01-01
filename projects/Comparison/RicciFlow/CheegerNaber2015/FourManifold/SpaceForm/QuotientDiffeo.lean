/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.Descent
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-! # Orthogonal conjugacy induces a diffeomorphism of the actual spherical link manifolds -/

noncomputable section
open Set Function Manifold Metric
open scoped Manifold ContDiff
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] [NeZero n]
local notation "S" => sphere (0:E) 1

/-- Smooth descent along the native local sections of a round quotient. The base map is
determined pointwise by its composition with the covering projection. -/
theorem exists_smooth_map_of_orthogonal_orbit_map (D F : RoundSphereQuotient E n)
    (U : E ≃ₗᵢ[ℝ] E)
    (he : ∀ γ : D.Γ, ∃ δ : F.Γ, ∀ v : E, U (D.ρ γ v) = F.ρ δ (U v)) :
    ∃ f : D.Q → F.Q, ContMDiff (𝓡 n) (𝓡 n) ∞ f ∧
      ∀ u : S, f (D.proj u) = F.proj (sphereDiffeo (n := n) U u) := by
  classical
  let lift (x : D.Q) := (D.proj_surjective x).choose
  have hl (x : D.Q) : D.proj (lift x) = x := (D.proj_surjective x).choose_spec
  let f (x : D.Q) := F.proj (sphereDiffeo (n := n) U (lift x))
  have hp (u : S) : f (D.proj u) = F.proj (sphereDiffeo (n := n) U u) := by
    obtain ⟨γ,hγ⟩ := D.proj_eq_imp u (lift (D.proj u)) (hl _).symm
    obtain ⟨δ,hδ⟩ := he γ
    have hS : sphereDiffeo (n := n) U (sphereDiffeo (n := n) (D.ρ γ) u) =
        sphereDiffeo (n := n) (F.ρ δ) (sphereDiffeo (n := n) U u) := Subtype.ext (hδ u.val)
    change F.proj (sphereDiffeo (n := n) U (lift (D.proj u))) = _
    rw [← hγ,hS,F.proj_smul]
  refine ⟨f,?_,hp⟩
  intro x
  let L := D.sectionAt x
  let x' : L.baseNeighborhood := ⟨x,L.mem_baseNeighborhood⟩
  apply (contMDiffAt_subtype_iff (x := x')).mp
  have hlocal : (fun y : L.baseNeighborhood => f y.val) =
      fun y => F.proj (sphereDiffeo (n := n) U (L.toSphere y)) := by
    funext y
    exact (congrArg f (L.toSphere_proj y)).symm.trans (hp _)
  rw [hlocal]
  exact (F.proj_smooth.comp ((sphereDiffeo (n := n) U).contMDiff.comp L.toSphere_contMDiff)) x'

/-- A conjugacy of the deck subgroups identifies the actual quotient smooth manifolds
and intertwines both projections. -/
theorem exists_quotient_diffeomorph_of_conjugate (D F : RoundSphereQuotient E n)
    (U : E ≃ₗᵢ[ℝ] E) (hc : D.ρ.range.map (MulAut.conj U).toMonoidHom = F.ρ.range) :
    ∃ f : D.Q ≃ₘ⟮𝓡 n, 𝓡 n⟯ F.Q, ∀ z : S,
      f (D.proj z) = F.proj (sphereDiffeo (n := n) U z) := by
  have hfwd (γ : D.Γ) : ∃ δ : F.Γ, ∀ v : E, U (D.ρ γ v) = F.ρ δ (U v) := by
    have hmem : MulAut.conj U (D.ρ γ) ∈ F.ρ.range := hc ▸ ⟨D.ρ γ,⟨γ,rfl⟩,rfl⟩
    obtain ⟨δ,hδ⟩ := hmem
    refine ⟨δ,fun v => ?_⟩
    rw [hδ]
    change _ = U (D.ρ γ (U.symm (U v)))
    rw [U.symm_apply_apply]
  have hrev (δ : F.Γ) : ∃ γ : D.Γ, ∀ v : E, U.symm (F.ρ δ v) = D.ρ γ (U.symm v) := by
    have hmem : F.ρ δ ∈ D.ρ.range.map (MulAut.conj U).toMonoidHom := hc.symm ▸ ⟨δ,rfl⟩
    obtain ⟨_,⟨γ,rfl⟩,hδ⟩ := hmem
    refine ⟨γ,fun v => ?_⟩
    rw [← hδ]
    change U.symm (U (D.ρ γ (U.symm v))) = _
    rw [U.symm_apply_apply]
  obtain ⟨f,hf,hfp⟩ := exists_smooth_map_of_orthogonal_orbit_map D F U hfwd
  obtain ⟨q,hq,hqp⟩ := exists_smooth_map_of_orthogonal_orbit_map F D U.symm hrev
  refine ⟨⟨⟨f,q,?_,?_⟩,hf,hq⟩,hfp⟩
  · intro x
    obtain ⟨z,rfl⟩ := D.proj_surjective x
    rw [hfp,hqp]
    exact congrArg D.proj (Subtype.ext (U.symm_apply_apply z.val))
  · intro x
    obtain ⟨z,rfl⟩ := F.proj_surjective x
    rw [hqp,hfp]
    exact congrArg F.proj (Subtype.ext (U.apply_symm_apply z.val))

end DifferentialGeometry.FourManifold
