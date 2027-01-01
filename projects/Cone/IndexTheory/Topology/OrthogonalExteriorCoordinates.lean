import IndexTheory.Topology.OrientedOrthogonalPolar
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.OpenCodRestrict
import DifferentialGeometry.Topology.Manifold.FiniteCollarBoundaryAtlas

/-! # Actual quotient coordinates on a Euclidean exterior -/
noncomputable section
open Set Manifold DifferentialGeometry DifferentialGeometry.Topology Metric
open scoped Manifold ContDiff Topology
namespace IndexTheory
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : E4) 1
local notation "U4" => (TopologicalSpace.Opens.mk ({0}ᶜ : Set E4) isOpen_compl_singleton)
variable {Γ : Type*} [Group Γ] [Finite Γ]
  (ρ : Γ →* (E4 ≃ₗᵢ[ℝ] E4))
  (hdet : ∀ a, LinearMap.det (ρ a).toLinearEquiv.toLinearMap = 1)
  (hfree : ∀ a : Γ, ∀ x : S3, ρ a (x : E4) = x → a = 1)
  (R₀ : ℝ) (hR₀ : 0 ≤ R₀)
local notation "Ext" => (TopologicalSpace.Opens.mk (Set.preimage (norm : E4 → ℝ) (Ioi R₀)) (isOpen_Ioi.preimage continuous_norm))

/-- The canonical quotient angular coordinate and the shifted physical radius
on the actual open Euclidean exterior. -/
def orthogonalExteriorCoordinates :
    Ext → (orthogonalSphereQuotientManifold ρ hdet hfree).Carrier × ℝ := fun x =>
  let y : U4 := ⟨x.val, by
    change x.val ≠ 0
    exact ne_of_apply_ne norm (by simpa only [norm_zero] using ne_of_gt (hR₀.trans_lt x.property))⟩
  ((puncturedOrthogonalProjection ρ hdet hfree y).1, ‖x.val‖ - R₀)

@[simp] theorem orthogonalExteriorCoordinates_radius (x : Ext) :
    (orthogonalExteriorCoordinates ρ hdet hfree R₀ hR₀ x).2 = ‖x.val‖ - R₀ := rfl

/-- Both the quotient angular coordinate and the shifted physical radius are
smooth, and their joint differential is invertible on the actual exterior. -/
theorem orthogonalExteriorCoordinates_isLocalDiffeomorph :
    IsLocalDiffeomorph (𝓡 4) ((𝓡 3).prod 𝓘(ℝ)) ∞
      (orthogonalExteriorCoordinates ρ hdet hfree R₀ hR₀) := by
  let f : Ext → U4 := fun x => ⟨x.val, by
    change x.val ≠ 0
    exact ne_of_apply_ne norm (by simpa only [norm_zero] using ne_of_gt (hR₀.trans_lt x.property))⟩
  have hf : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ f := fun x =>
    isLocalDiffeomorphAt_subtypeCodRestrict (fun y : Ext => (f y).property)
      (isLocalDiffeomorph_subtype_val Ext x)
  let q : U4 → (orthogonalSphereQuotientManifold ρ hdet hfree).Carrier × ℝ :=
    fun x => ((puncturedOrthogonalProjection ρ hdet hfree x).1,
      ((puncturedOrthogonalProjection ρ hdet hfree x).2 : ℝ))
  let shift := (Diffeomorph.refl (𝓡 3)
    (orthogonalSphereQuotientManifold ρ hdet hfree).Carrier ∞).prodCongr
      (translateDiffeomorph (-R₀))
  have heq : orthogonalExteriorCoordinates ρ hdet hfree R₀ hR₀ = shift ∘ q ∘ f := by
    funext x
    apply Prod.ext
    · rfl
    · change ‖x.val‖ - R₀ = ((puncturedOrthogonalProjection ρ hdet hfree (f x)).2 : ℝ) + -R₀
      rw [puncturedOrthogonalProjection_radius]
      rfl
  rw [heq]
  exact isLocalDiffeomorph_comp shift.isLocalDiffeomorph
    (isLocalDiffeomorph_comp (puncturedOrthogonalProjection_isLocalDiffeomorph ρ hdet hfree) hf)

/-- On an actual Euclidean coordinate sphere, the map retains the original
sphere quotient point and exactly the shifted physical radius. -/
theorem orthogonalExteriorCoordinates_smul
    (z : S3) {r : ℝ} (hr : R₀ < r) :
    orthogonalExteriorCoordinates ρ hdet hfree R₀ hR₀
      ⟨r • (z : E4), by
        change R₀ < ‖r • (z : E4)‖
        simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos (hR₀.trans_lt hr),
          mem_sphere_zero_iff_norm.mp z.property,mul_one] using hr⟩ =
      (orthogonalSphereProjection ρ hdet hfree z,r-R₀) := by
  have hrad : 0 < r := hR₀.trans_lt hr
  apply Prod.ext
  · simpa only [orthogonalExteriorCoordinates] using
      congrArg Prod.fst (puncturedOrthogonalProjection_smul ρ hdet hfree z hrad)
  · change ‖r • (z : E4)‖ - R₀ = r-R₀
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hrad,
      mem_sphere_zero_iff_norm.mp z.property,mul_one]

end IndexTheory
