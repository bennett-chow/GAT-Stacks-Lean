import IndexTheory.Topology.OrthogonalExteriorCoordinates
import IndexTheory.Topology.OrthogonalExteriorCover
import IndexTheory.Geometry.OrthogonalExteriorMetric

/-! # The quotient covering of the actual open end -/
noncomputable section
open Set Manifold DifferentialGeometry Metric
open scoped Manifold ContDiff Topology
namespace IndexTheory
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {Γ : Type*} [Group Γ] [Finite Γ]
  (ρ : Γ →* (E4 ≃ₗᵢ[ℝ] E4))
  (hdet : ∀ a, LinearMap.det (ρ a).toLinearEquiv.toLinearMap = 1)
  (hfree : ∀ a : Γ, ∀ x : sphere (0 : E4) 1, ρ a (x : E4) = x → a = 1)
  (R₀ : ℝ) (hR₀ : 0 ≤ R₀)
  {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M]
local notation "Ext" => (TopologicalSpace.Opens.mk (Set.preimage (norm : E4 → ℝ) (Ioi R₀)) (isOpen_Ioi.preimage continuous_norm))
variable (p : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4)
  ((orthogonalSphereQuotientManifold ρ hdet hfree).Carrier × ℝ) M ∞)
  (hsource : p.source = univ ×ˢ Ioi (0 : ℝ))

/-- The same lifted exterior map, with codomain the actual open end chart. -/
def orthogonalExteriorEndCover : Ext → (TopologicalSpace.Opens.mk p.target p.open_target) :=
  fun x => ⟨orthogonalExteriorMap ρ hdet hfree R₀ hR₀ p x,
    p.map_source (by
      rw [hsource]
      exact ⟨mem_univ _,by
          change 0 < ‖x.val‖ - R₀
          exact sub_pos.mpr x.property⟩)⟩

/-- Restricting the codomain to the actual open end retains local smooth
invertibility. -/
theorem orthogonalExteriorEndCover_isLocalDiffeomorph :
    IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞
      (orthogonalExteriorEndCover ρ hdet hfree R₀ hR₀ p hsource) := by
  intro x
  exact isLocalDiffeomorphAt_subtypeCodRestrict
    (fun y => (orthogonalExteriorEndCover ρ hdet hfree R₀ hR₀ p hsource y).property)
    (orthogonalExteriorMap_isLocalDiffeomorph ρ hdet hfree R₀ hR₀ p
      (by rw [hsource]) x)

/-- The fibers over the actual end have the original group order. The inverse
chart is used in the proof, so no independent degree or sheet count is assumed. -/
theorem orthogonalExteriorEndCover_encard_fiber
    (y : TopologicalSpace.Opens.mk p.target p.open_target) :
    {x : Ext | orthogonalExteriorEndCover ρ hdet hfree R₀ hR₀ p hsource x = y}.encard =
      (Nat.card Γ : ℕ∞) := by
  have hs : p.symm y.val ∈ univ ×ˢ Ioi (0 : ℝ) :=
    hsource ▸ p.map_target y.property
  have he : {x : Ext | orthogonalExteriorEndCover ρ hdet hfree R₀ hR₀ p hsource x = y} =
      {x : Ext | orthogonalExteriorCoordinates ρ hdet hfree R₀ hR₀ x = p.symm y.val} := by
    ext x
    constructor
    · intro hx
      have hm := congrArg Subtype.val hx
      have hxsrc : orthogonalExteriorCoordinates ρ hdet hfree R₀ hR₀ x ∈ p.source := by
        rw [hsource]
        exact ⟨mem_univ _,by
          change 0 < ‖x.val‖ - R₀
          exact sub_pos.mpr x.property⟩
      exact (p.left_inv hxsrc).symm.trans (congrArg p.symm hm)
    · intro hx
      apply Subtype.ext
      change p (orthogonalExteriorCoordinates ρ hdet hfree R₀ hR₀ x) = y.val
      rw [hx]
      exact p.right_inv y.property
  rw [he]
  exact orthogonalExteriorCoordinates_encard_fiber ρ hdet hfree R₀ hR₀ _ hs.2

/-- The radius obtained from the inverse physical end chart is the actual
Euclidean radius of each lift. -/
theorem orthogonalExteriorEndCover_radius (x : Ext) :
    (p.symm (orthogonalExteriorEndCover ρ hdet hfree R₀ hR₀ p hsource x).val).2 + R₀ =
      ‖x.val‖ := by
  have hs : orthogonalExteriorCoordinates ρ hdet hfree R₀ hR₀ x ∈ p.source := by
    rw [hsource]
    refine ⟨mem_univ _,?_⟩
    change 0 < ‖x.val‖ - R₀
    exact sub_pos.mpr x.property
  change (p.symm (p (orthogonalExteriorCoordinates ρ hdet hfree R₀ hR₀ x))).2 + R₀ = _
  have he := congrArg (fun z => z.2 + R₀) (p.left_inv hs)
  exact he.trans (sub_add_cancel ‖x.val‖ R₀)

end IndexTheory
