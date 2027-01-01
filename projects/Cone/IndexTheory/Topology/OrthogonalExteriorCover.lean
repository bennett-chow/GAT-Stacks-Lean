import IndexTheory.Topology.OrthogonalExteriorCoordinates

/-! # The actual number of sheets on an orthogonal quotient exterior -/
noncomputable section
open Set Manifold DifferentialGeometry Metric
open scoped Manifold ContDiff Topology
namespace IndexTheory
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "U4" => (TopologicalSpace.Opens.mk ({0}ᶜ : Set E4) isOpen_compl_singleton)
variable {Γ : Type*} [Group Γ] [Finite Γ]
  (ρ : Γ →* (E4 ≃ₗᵢ[ℝ] E4))
  (hdet : ∀ a, LinearMap.det (ρ a).toLinearEquiv.toLinearMap = 1)
  (hfree : ∀ a : Γ, ∀ x : sphere (0 : E4) 1, ρ a (x : E4) = x → a = 1)
  (R₀ : ℝ) (hR₀ : 0 ≤ R₀)
local notation "Ext" => (TopologicalSpace.Opens.mk (Set.preimage (norm : E4 → ℝ) (Ioi R₀)) (isOpen_Ioi.preimage continuous_norm))

/-- Restricting to the physical exterior and translating its radial coordinate
preserves the sheet number of the original group action. -/
theorem orthogonalExteriorCoordinates_encard_fiber
    (y : (orthogonalSphereQuotientManifold ρ hdet hfree).Carrier × ℝ)
    (hy : 0 < y.2) :
    {x : Ext | orthogonalExteriorCoordinates ρ hdet hfree R₀ hR₀ x = y}.encard =
      (Nat.card Γ : ℕ∞) := by
  let z : (orthogonalSphereQuotientManifold ρ hdet hfree).Carrier × Ioi (0 : ℝ) :=
    (y.1, ⟨y.2 + R₀, add_pos_of_pos_of_nonneg hy hR₀⟩)
  let f : Ext → U4 := fun x => ⟨x.val, by
    change x.val ≠ 0
    exact ne_of_apply_ne norm (by simpa only [norm_zero] using ne_of_gt (hR₀.trans_lt x.property))⟩
  have hf (x : Ext) :
      orthogonalExteriorCoordinates ρ hdet hfree R₀ hR₀ x = y ↔
        puncturedOrthogonalProjection ρ hdet hfree (f x) = z := by
    constructor
    · intro h
      apply Prod.ext
      · simpa only [orthogonalExteriorCoordinates] using congrArg Prod.fst h
      · apply Subtype.ext
        have hr := congrArg Prod.snd h
        change ‖x.val‖ - R₀ = y.2 at hr
        change ((puncturedOrthogonalProjection ρ hdet hfree (f x)).2 : ℝ) = y.2 + R₀
        rw [puncturedOrthogonalProjection_radius]
        exact sub_eq_iff_eq_add.mp hr
    · intro h
      apply Prod.ext
      · simpa only [orthogonalExteriorCoordinates] using congrArg Prod.fst h
      · have hr := congrArg (fun a => (a.2 : ℝ)) h
        rw [puncturedOrthogonalProjection_radius] at hr
        change ‖x.val‖ - R₀ = y.2
        exact sub_eq_iff_eq_add.mpr hr
  have hx (x : {u : U4 | puncturedOrthogonalProjection ρ hdet hfree u = z}) :
      R₀ < ‖x.val.val‖ := by
    have hr := congrArg (fun a => (a.2 : ℝ)) x.property
    rw [puncturedOrthogonalProjection_radius] at hr
    change ‖x.val.val‖ = y.2 + R₀ at hr
    rw [hr]
    exact lt_add_of_pos_left _ hy
  let e : {x : Ext | orthogonalExteriorCoordinates ρ hdet hfree R₀ hR₀ x = y} ≃
      {u : U4 | puncturedOrthogonalProjection ρ hdet hfree u = z} := {
    toFun := fun x => ⟨f x.val, (hf x.val).mp x.property⟩
    invFun := fun x => ⟨⟨x.val.val, hx x⟩, (hf _).mpr x.property⟩
    left_inv := fun x => rfl
    right_inv := fun x => rfl }
  exact (ENat.card_congr e).trans
    (puncturedOrthogonalProjection_encard_fiber ρ hdet hfree z)

end IndexTheory
